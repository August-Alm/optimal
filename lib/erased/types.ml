type ty = Base | Int | Float | Bool | Unit | String | Param of int | Arr of ty * ty | Data of int * ty list
[@@deriving yojson]
type data_decl = { arity : int; constructors : ty list list }

module Ranked = struct
  type t = Base of int | Int of int | Float of int | Bool of int | Unit of int | String of int | Arr of t * t * int | Data of int
end

type ranked = Ranked.t
type layout = { family : int; args : ranked list; rank : int; fields : ranked list list }
type table = layout array

exception Error of string

type origin = { spelling : string; location : Information.span; owner : string option }

let lookup what items index =
  if index < 0 then raise (Error what);
  match List.nth_opt items index with Some item -> item | None -> raise (Error what)

let rec pairwise pred left right = match left, right with
  | [], [] -> true
  | first :: rest, second :: others -> pred first second && pairwise pred rest others
  | _ -> false

let rec rank table = function
  | Ranked.Base value | Ranked.Int value | Ranked.Float value | Ranked.Bool value | Ranked.Unit value | Ranked.String value -> value
  | Ranked.Arr (dom, cod, extra) -> max (rank table dom + 1) (rank table cod) + extra
  | Ranked.Data slot -> table.(slot).rank

let rec valid table = function
  | Ranked.Base value | Ranked.Int value | Ranked.Float value | Ranked.Bool value | Ranked.Unit value | Ranked.String value -> value >= 0
  | Ranked.Arr (dom, cod, extra) -> extra >= 0 && valid table dom && valid table cod
  | Ranked.Data slot -> slot >= 0 && slot < Array.length table

let rec fits table params annotation ranked =
  match annotation, ranked with
  | Base, Ranked.Base value | Int, Ranked.Int value | Float, Ranked.Float value | Bool, Ranked.Bool value
  | Unit, Ranked.Unit value | String, Ranked.String value -> value >= 0
  | Param index, _ -> index >= 0 && List.nth_opt params index = Some ranked
  | Arr (dom, cod), Ranked.Arr (input, output, extra) ->
      extra >= 0 && fits table params dom input && fits table params cod output
  | Data (family, args), Ranked.Data slot when valid table ranked ->
      let layout = table.(slot) in
      family = layout.family && pairwise (fits table params) args layout.args
  | _ -> false

let table_ok decls table =
  Array.for_all (fun layout ->
    layout.family >= 0 && layout.rank >= 0 &&
    match List.nth_opt decls layout.family with
    | None -> false
    | Some decl ->
        decl.arity = List.length layout.args && List.for_all (valid table) layout.args &&
        pairwise (pairwise (fits table layout.args)) decl.constructors layout.fields &&
        List.for_all (List.for_all (fun field -> rank table field <= layout.rank)) layout.fields)
    table

module Ranks = struct
  type var = int
  type restriction = Initializer of origin option | Argument | Field | Conditional | Match
  type reason =
    | Structural | Domain | Codomain | Equality | DataField | Condition | Scrutinee | Imported
    | Capture of origin * restriction * (var * origin) list
  type edge = var * var * int * reason
  type t = { mutable size : int; mutable edges : edge list }
  exception Cycle of edge list

  let create () = { size = 0; edges = [] }
  let fresh graph =
    let index = graph.size in
    graph.size <- index + 1;
    index

  let le ?(strict = false) ?(reason = Structural) graph smaller larger =
    graph.edges <- (smaller, larger, Bool.to_int strict, reason) :: graph.edges

  let equal graph left right =
    le ~reason:Equality graph left right;
    le ~reason:Equality graph right left

  let reject graph component src dst =
    let fallback () = raise (Error "strict rank cycle") in
    let inside node = component.(node) = component.(src) in
    if not (List.exists (function
      | from, into, _, Capture _ -> inside from && inside into
      | _ -> false) graph.edges) then fallback ();
    let successors = Array.make graph.size [] in
    List.iter (fun ((from, into, _, _) as edge) ->
      if inside from && inside into then successors.(from) <- edge :: successors.(from)) graph.edges;
    let strict = List.find (fun (_, into, weight, _) -> into = dst && weight > 0) successors.(src) in
    let previous = Array.make graph.size None and pending = Queue.create () in
    previous.(dst) <- Some strict;
    Queue.add dst pending;
    while previous.(src) = None && not (Queue.is_empty pending) do
      List.iter (fun ((_, into, _, _) as edge) ->
        if previous.(into) = None then begin
          previous.(into) <- Some edge;
          Queue.add into pending
        end) successors.(Queue.take pending)
    done;
    let rec path node edges =
      if node = dst then strict :: edges else match previous.(node) with
      | None -> fallback ()
      | Some ((from, _, _, _) as edge) -> path from (edge :: edges)
    in
    let cycle = path src [] in
    if List.exists (function _, _, _, Capture _ -> true | _ -> false) cycle then raise (Cycle cycle);
    fallback ()

  let solve graph =
    let outgoing = Array.make graph.size [] and incoming = Array.make graph.size [] in
    List.iter (fun (src, dst, weight, _) ->
      outgoing.(src) <- (dst, weight) :: outgoing.(src);
      incoming.(dst) <- src :: incoming.(dst)) graph.edges;
    let seen = Array.make graph.size false and order = ref [] in
    let rec visit stack = function
      | [] -> (match stack with
          | [] -> ()
          | (node, rest) :: pending -> order := node :: !order; visit pending rest)
      | (node, _) :: rest when seen.(node) -> visit stack rest
      | (node, _) :: rest ->
          seen.(node) <- true;
          visit ((node, rest) :: stack) outgoing.(node)
    in
    for node = 0 to graph.size - 1 do
      if not seen.(node) then visit [] [node, 0]
    done;
    let component = Array.make graph.size (-1) and values = Array.make graph.size 0 in
    let rec collect root members = function
      | [] -> members
      | node :: rest when component.(node) <> -1 -> collect root members rest
      | node :: rest ->
          component.(node) <- root;
          collect root (node :: members) (List.rev_append incoming.(node) rest)
    in
    List.iter (fun root ->
      if component.(root) = -1 then begin
        let members = collect root [] [root] in
        let value = List.fold_left (fun acc node -> max acc values.(node)) 0 members in
        List.iter (fun node ->
          values.(node) <- value;
          List.iter (fun (dst, weight) ->
            if component.(dst) = root then begin
              if weight > 0 then reject graph component node dst
            end else values.(dst) <- max values.(dst) (value + weight)) outgoing.(node)) members
      end) !order;
    values
end

module Infer = struct
  type typ = { id : Ranks.var; shape : shape }
  and shape = Atom | Integer | Floating | Boolean | Singleton | Buffer | Rigid of int | Arrow of typ * typ | Slot of slot
  and slot = {
    family : int;
    args : typ list;
    rows : typ list option array;
    mutable parent : typ option;
    mutable size : int;
  }

  type state = {
    decls : data_decl array;
    ranks : Ranks.t;
    mutable slots : typ list;
    mutable obligations : (string * typ list * typ) list;
  }

  let create decls = { decls = Array.of_list decls; ranks = Ranks.create (); slots = []; obligations = [] }
  let decl state family =
    if family < 0 || family >= Array.length state.decls then raise (Error "unknown family");
    state.decls.(family)

  let rec root ty = match ty.shape with
    | Slot ({ parent = Some parent; _ } as slot) ->
        let representative = root parent in
        slot.parent <- Some representative;
        representative
    | _ -> ty

  let layout ty = match (root ty).shape with
    | Slot slot -> slot
    | _ -> raise (Error "expected data")

  let fresh state shape = { id = Ranks.fresh state.ranks; shape }
  let arrow state dom cod =
    let result = fresh state (Arrow (dom, cod)) in
    Ranks.le ~strict:true ~reason:Domain state.ranks dom.id result.id;
    Ranks.le ~reason:Codomain state.ranks cod.id result.id;
    result

  let data state family args =
    let declaration = decl state family in
    if List.length args <> declaration.arity then raise (Error "data arity");
    let rows = Array.make (List.length declaration.constructors) None in
    let ty = fresh state (Slot { family; args; rows; parent = None; size = 1 }) in
    state.slots <- ty :: state.slots;
    ty

  let rec instantiate state params = function
    | Base -> fresh state Atom
    | Int -> fresh state Integer
    | Float -> fresh state Floating
    | Bool -> fresh state Boolean
    | Unit -> fresh state Singleton
    | String -> fresh state Buffer
    | Param index -> lookup "unknown parameter" params index
    | Arr (dom, cod) -> arrow state (instantiate state params dom) (instantiate state params cod)
    | Data (family, args) -> data state family (List.map (instantiate state params) args)

  let rec unify state left right =
    let left = root left and right = root right in
    if left != right then begin
      Ranks.equal state.ranks left.id right.id;
      match left.shape, right.shape with
      | Atom, Atom | Integer, Integer | Floating, Floating | Boolean, Boolean | Singleton, Singleton | Buffer, Buffer -> ()
      | Rigid first, Rigid second when first = second -> ()
      | Arrow (dom, cod), Arrow (input, output) ->
          unify state dom input;
          unify state cod output
      | Slot first, Slot second when first.family = second.family ->
          let winner, large, small =
            if first.size >= second.size then left, first, second else right, second, first in
          small.parent <- Some winner;
          large.size <- large.size + small.size;
          List.iter2 (unify state) large.args small.args;
          Array.iteri (fun tag row -> match row with
            | None -> ()
            | Some fields ->
                let target = layout winner in
                match target.rows.(tag) with
                | None -> target.rows.(tag) <- row
                | Some existing -> List.iter2 (unify state) existing fields) small.rows
      | _ -> raise (Error "type mismatch")
    end

  let row state ty tag =
    let slot = layout ty in
    if tag < 0 || tag >= Array.length slot.rows then raise (Error "unknown constructor");
    match slot.rows.(tag) with
    | Some fields -> fields
    | None ->
        let annotations = List.nth (decl state slot.family).constructors tag in
        let fields = List.map (instantiate state slot.args) annotations in
        List.iter (fun field -> Ranks.le ~reason:DataField state.ranks field.id ty.id) fields;
        slot.rows.(tag) <- Some fields;
        fields

  let check_finite state =
    let depths = Ranks.create () and families = Hashtbl.create 16 in
    let rec parameters family =
      match Hashtbl.find_opt families family with
      | Some params -> params
      | None ->
          let declaration = decl state family in
          if declaration.arity < 0 then raise (Error "negative arity");
          let params = List.init declaration.arity (fun _ -> Ranks.fresh depths) in
          Hashtbl.add families family params;
          List.iter (List.iter (fun field -> ignore (depth params field))) declaration.constructors;
          params
    and depth params annotation =
      let enclosing children =
        let outer = Ranks.fresh depths in
        List.iter (fun child -> Ranks.le ~strict:true depths child outer) children;
        outer
      in
      match annotation with
      | Base | Int | Float | Bool | Unit | String -> Ranks.fresh depths
      | Param index -> lookup "unknown field parameter" params index
      | Arr (dom, cod) -> enclosing [depth params dom; depth params cod]
      | Data (family, args) ->
          let targets = parameters family in
          if List.length args <> List.length targets then raise (Error "data arity");
          let children = List.map (depth params) args in
          List.iter2 (Ranks.le depths) children targets;
          enclosing children
    in
    List.iter (fun ty -> ignore (parameters (layout ty).family)) state.slots;
    try ignore (Ranks.solve depths) with Error _ -> raise (Error "unbounded layout arguments")

  let complete state =
    check_finite state;
    let cache = Hashtbl.create 32 and pending = Queue.create () in
    let intern key make = match Hashtbl.find_opt cache key with
      | Some ty -> ty
      | None ->
          let ty = make () in
          Hashtbl.add cache key ty;
          ty
    in
    let rec minimal params = function
      | Param index -> root (lookup "unknown parameter" params index)
      | Base -> intern `Base (fun () -> fresh state Atom)
      | Int -> intern `Int (fun () -> fresh state Integer)
      | Float -> intern `Float (fun () -> fresh state Floating)
      | Bool -> intern `Bool (fun () -> fresh state Boolean)
      | Unit -> intern `Unit (fun () -> fresh state Singleton)
      | String -> intern `String (fun () -> fresh state Buffer)
      | Arr (dom, cod) ->
          let dom = minimal params dom and cod = minimal params cod in
          intern (`Arrow (dom.id, cod.id)) (fun () -> arrow state dom cod)
      | Data (family, args) ->
          let args = List.map (minimal params) args in
          intern (`Data (family, List.map (fun ty -> ty.id) args)) (fun () ->
            let ty = data state family args in
            Queue.add ty pending;
            ty)
    in
    List.iter (fun ty -> if root ty == ty then Queue.add ty pending) state.slots;
    while not (Queue.is_empty pending) do
      let ty = Queue.take pending in
      let slot = layout ty in
      List.iteri (fun tag annotations ->
        if Option.is_none slot.rows.(tag) then begin
          let fields = List.map (minimal slot.args) annotations in
          List.iter (fun field -> Ranks.le ~reason:DataField state.ranks field.id ty.id) fields;
          slot.rows.(tag) <- Some fields
        end) (decl state slot.family).constructors
    done

  let solve state result =
    complete state;
    let ranks = Ranks.solve state.ranks in
    let slots = List.filter (fun ty -> root ty == ty) state.slots |> Array.of_list in
    let indices = Array.make state.ranks.size (-1) in
    Array.iteri (fun index ty -> indices.(ty.id) <- index) slots;
    let rec resolve ty = match ty.shape with
      | Atom | Rigid _ -> Ranked.Base ranks.(ty.id)
      | Integer -> Ranked.Int ranks.(ty.id)
      | Floating -> Ranked.Float ranks.(ty.id)
      | Boolean -> Ranked.Bool ranks.(ty.id)
      | Singleton -> Ranked.Unit ranks.(ty.id)
      | Buffer -> Ranked.String ranks.(ty.id)
      | Arrow (dom, cod) ->
          let minimum = max (ranks.(dom.id) + 1) ranks.(cod.id) in
          Ranked.Arr (resolve dom, resolve cod, ranks.(ty.id) - minimum)
      | Slot _ -> Ranked.Data indices.((root ty).id)
    in
    let table = Array.map (fun ty ->
      let slot = layout ty in
      let fields = Array.to_list slot.rows |> List.map (fun row -> List.map resolve (Option.get row)) in
      { family = slot.family; args = List.map resolve slot.args; rank = ranks.(ty.id); fields }) slots in
    table, resolve result
end