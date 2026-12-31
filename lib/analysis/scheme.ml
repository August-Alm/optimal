open Types
open Infer

type node =
    Parameter of int
  | BaseType | IntType | FloatType | BoolType | UnitType | StringType | Function of int * int
  | Layout of int * int list * int list option array
[@@deriving yojson]

type t = {
  arity : int;
  nodes : node array;
  edges : (int * int * int) list;
  exports : int list;
  obligations : (string * int list * int) list;
} [@@deriving yojson]

let capture (state : state) params exports =
  let nodes = Array.make state.ranks.size BaseType in
  let seen = Array.make state.ranks.size false in
  let rec visit ty =
    let ty = root ty in
    if not seen.(ty.id) then begin
      seen.(ty.id) <- true;
      nodes.(ty.id) <- (match ty.shape with
        | Rigid index -> Parameter index
        | Atom -> BaseType | Integer -> IntType | Floating -> FloatType | Boolean -> BoolType
        | Singleton -> UnitType
        | Buffer -> StringType
        | Arrow (dom, cod) -> Function (visit dom, visit cod)
        | Slot slot -> Layout (slot.family, List.map visit slot.args,
            Array.map (Option.map (List.map visit)) slot.rows))
    end;
    ty.id
  in
  List.iter (fun ty -> ignore (visit ty)) params;
  List.iter (fun ty -> ignore (visit ty)) state.slots;
  let exports = List.map visit exports in
  let obligations = List.map (fun (name, args, result) ->
    name, List.map visit args, visit result) state.obligations in
  let edges = List.map (fun (src, dst, weight, _) -> src, dst, weight) state.ranks.edges in
  { arity = List.length params; nodes; edges; exports; obligations }

let defer (state : state) name args result =
  state.obligations <- (name, args, result) :: state.obligations

let instantiate ?(require = defer) families scheme state params =
  if List.length params <> scheme.arity then raise (Error "group arity");
  let values = Array.make (Array.length scheme.nodes) None in
  let rec get index = match values.(index) with
    | Some ty -> ty
    | None ->
        let ty = match scheme.nodes.(index) with
          | Parameter number -> lookup "unknown parameter" params number
          | BaseType -> fresh state Atom | IntType -> fresh state Integer | BoolType -> fresh state Boolean
          | FloatType -> fresh state Floating
          | UnitType -> fresh state Singleton
          | StringType -> fresh state Buffer
          | Function (dom, cod) -> fresh state (Arrow (get dom, get cod))
          | Layout (family, args, _) -> data state families.(family) (List.map get args)
        in
        values.(index) <- Some ty;
        ty
  in
  Array.iteri (fun index -> function
    | Layout (_, _, rows) ->
        let slot = layout (get index) in
        Array.iteri (fun tag fields -> slot.rows.(tag) <- Option.map (List.map get) fields) rows
    | _ -> ()) scheme.nodes;
  List.iter (fun (smaller, larger, weight) ->
    Ranks.le ~strict:(weight = 1) ~reason:Imported state.ranks (get smaller).id (get larger).id) scheme.edges;
  List.iter (fun (name, args, result) -> require state name (List.map get args) (get result)) scheme.obligations;
  List.map get scheme.exports