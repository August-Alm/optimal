open Scalar

type value = Scalar of expr | Product of value * value | Choice of expr * value * value

let unsupported () = reject "unsupported tuple expression"
let scalar = function Scalar expr -> expr | _ -> unsupported ()

let choice test yes no = match yes, no with
  | Scalar left, Scalar right -> Scalar (Branch (test, left, right))
  | _ -> Choice (test, yes, no)

let rec shape leaf = function
  | Core.Int | Bool | Float -> leaf ()
  | Product fields ->
      let rec tree = function
        | [] -> unsupported ()
        | [field] -> shape leaf field
        | fields ->
            let half = List.length fields / 2 in
            let left, right = List.take half fields, List.drop half fields in
            let first = tree left in
            Product (first, tree right) in
      tree fields
  | _ -> unsupported ()

let signature ty =
  let rec split acc = function
    | Core.Arr (arg, rest) -> split (arg :: acc) rest
    | result -> List.rev acc, result in
  split [] ty

let decode budget resolve require (graph : Pine.definition) inputs =
  let open Pine in
  let slots = graph.slots in
  let first node = slots.(2 * node) and second node = slots.(2 * node + 1) in
  let sources = Array.make (Array.length slots / 2) (Era, Era) in
  let index port peer = match port with
    | (Case (_, node) | Opr (_, node) | App node) -> sources.(node) <- port, peer
    | _ -> () in
  Array.iteri (fun pos port -> index port (Slot pos)) slots;
  List.iter (fun (left, right) -> index left right; index right left) graph.redexes;
  let bindings = Array.make (Array.length slots) None in
  let rec bind pos value = match slots.(pos) with
    | Dup (_, node) -> bind (2 * node) value; bind (2 * node + 1) value
    | Select node ->
        (match value with
         | Product (left, right) -> bind (2 * node) left; bind (2 * node + 1) right
         | _ -> unsupported ())
    | _ -> bindings.(pos) <- Some value in
  let rec read ?(head = false) port =
    decr budget;
    if !budget < 0 then unsupported ();
    match port with
    | Num number -> Scalar (Constant number)
    | Pair node -> Product (read (first node), read (second node))
    | Slot pos ->
        (match bindings.(pos) with
         | Some value -> value
         | None when pos mod 2 = 1 ->
             let node = pos / 2 in
             let atom port = scalar (read port) in
             (match sources.(node) with
              | Case (1, _), source ->
                  let value = read source in
                  require head value;
                  apply head (first node) value
              | App _, (Lam binder as fn) ->
                  let result = apply head fn (read (first node)) in
                  (match first binder, result with
                   | Dup _, Product _ -> reject "shared tuple initializer"
                   | _ -> result)
              | App _, fn -> call [read (first node)] fn
              | Opr (Swi, _), test ->
                  (match first node with
                   | Pair pair -> choice (atom test) (read (second pair)) (read (first pair))
                   | _ -> unsupported ())
              | Opr (op, _), left ->
                  Scalar (Binary (operation op, atom left, atom (first node)))
              | _ -> unsupported ())
         | None -> unsupported ())
    | _ -> unsupported ()
  and apply head fn arg = match fn with
    | Lam node -> bind (2 * node) arg; read ~head (second node)
    | _ -> unsupported ()
  and call args = function
    | Slot pos when pos mod 2 = 1 ->
        let node = pos / 2 in
        (match sources.(node) with
         | App _, Ref key when first node = Era -> resolve key args
         | App _, fn -> call (read (first node) :: args) fn
         | _ -> unsupported ())
    | _ -> unsupported () in
  let rec parameters port args = match args, port with
    | [], _ -> read ~head:true port
    | arg :: rest, Lam node -> bind (2 * node) arg; parameters (second node) rest
    | _ -> unsupported () in
  match graph.root with
  | Lam node when first node = Era -> parameters (second node) inputs
  | _ -> unsupported ()

let rec variables = function
  | Scalar (Variable index) -> Vars.singleton index
  | Product (left, right) -> Vars.union (variables left) (variables right)
  | _ -> unsupported ()

let rec forces fields = function
  | Variable index -> Vars.mem index fields
  | Constant _ -> false
  | Binary (_, left, right) -> forces fields left || forces fields right
  | Call (_, args) -> List.exists (forces fields) args
  | Branch (test, yes, no) -> forces fields test || (forces fields yes && forces fields no)
  | Let _ -> unsupported ()

let rec strict = function
  | Variable _ | Constant _ -> true
  | Binary (_, left, right) -> strict left && strict right
  | Branch (test, yes, no) -> strict test && strict yes && strict no && Vars.equal (demand yes) (demand no)
  | Call _ | Let _ -> false

let check_size budget value =
  let spend () = decr budget; if !budget < 0 then unsupported () in
  let rec expr term =
    spend ();
    match term with
    | Variable _ | Constant _ -> ()
    | Binary (_, left, right) -> expr left; expr right
    | Branch (test, yes, no) -> expr test; expr yes; expr no
    | Call (_, args) -> List.iter expr args
    | Let _ -> unsupported () in
  let rec visit = function
    | Scalar term -> expr term
    | Product (left, right) -> spend (); visit left; visit right
    | Choice (test, yes, no) -> expr test; visit yes; visit no in
  visit value

let boundary net register env products =
  let open Pine in
  let rec emit expr target =
    let inputs = ref [] and names = Hashtbl.create 8 in
    let input term =
      let index = List.length !inputs in
      inputs := term :: !inputs;
      Variable index in
    let rec lower = function
      | Variable index ->
          (match Hashtbl.find_opt names index with
           | Some var -> var
           | None ->
               let var = input env.(index) in
               Hashtbl.add names index var; var)
      | Constant _ as value -> value
      | Binary (op, left, right) -> Binary (op, lower left, lower right)
      | Call (code, args) -> Call (code, List.map lower args)
      | Branch (test, yes, no) when Vars.equal (demand yes) (demand no) && strict yes && strict no ->
          Branch (lower test, lower yes, lower no)
      | Branch (test, yes, no) ->
          let branches port =
            let pair, zero, nonzero = Net.pair net in
            Net.wire net pair port;
            emit no zero; emit yes nonzero in
          input (Lower.operator net Swi (emit test) branches)
      | Let _ -> unsupported () in
    match lower expr with
    | Variable index -> List.nth (List.rev !inputs) index target
    | Constant number -> Net.wire net (Num number) target
    | body ->
        let args = List.rev !inputs in
        let args = if args = [] then [Net.wire net (Num 0)] else args in
        invoke net (register (List.length args) body) args target in
  let rec result value target = match value with
    | Scalar expr -> emit expr target
    | Product (left, right) ->
      (match List.assq_opt value products with
       | Some forward -> forward target
       | None ->
         let pair, first, second = Net.pair net in
         Net.wire net pair target;
         result left first; result right second)
    | Choice (test, yes, no) ->
        let branches port =
          let pair, zero, nonzero = Net.pair net in
          Net.wire net pair port;
          result no zero; result yes nonzero in
        Lower.operator net Swi (emit test) branches target in
  result

let create table image =
  let open Pine in
  let templates = Array.make (Array.length image) None in
  let next = ref 0 in
  let scan = function
    | Dup (label, _) | Sup (label, _) -> next := max !next (label + 1)
    | _ -> () in
  Array.iter (fun graph ->
    scan graph.root; Array.iter scan graph.slots;
    List.iter (fun (left, right) -> scan left; scan right) graph.redexes) image;
  fun codes key (params, ty) ->
    let args, result = signature ty in
    let product = function Core.Product _ -> true | _ -> false in
    let uses_product = function Ref target, _ -> Option.is_some templates.(target) | _ -> false in
    if params <> [] || args = [] || not (List.exists product (result :: args) ||
      List.exists uses_product image.(key).redexes)
    then unsupported ();
    ignore (shape (fun () -> Scalar (Constant 0)) result);
    let arity = ref 0 in
    let inputs = List.map (shape (fun () -> incr arity; Scalar (Variable (!arity - 1)))) args in
    let required = ref [] and budget = ref 512 in
    let rec from_input value input = value == input || match input with
      | Product (left, right) -> from_input value left || from_input value right
      | _ -> false in
    let require head value = match value with
      | Product _ ->
          if List.exists (from_input value) inputs then required := (head, value) :: !required
      | _ -> unsupported () in
    let rec resolve target fields = match codes.(target) with
      | Some code ->
          let _, (fn : Scalar.func) = Hashtbl.find table (Printf.sprintf "$scalar%d" code) in
          if List.length fields <> fn.arity then unsupported ();
          Scalar (Call (code, List.map scalar fields))
      | None ->
          (match templates.(target) with
           | Some graph -> decode budget resolve (fun _ -> require false) graph fields
           | None -> unsupported ()) in
    let body = decode budget resolve require image.(key) inputs in
    check_size budget body;
    let gates = List.filter_map (fun (head, value) ->
      let fields = variables value in
      match body with
      | Scalar expr | Choice (expr, _, _) when forces fields expr -> None
      | _ when head && List.memq value inputs -> Some value
      | _ -> unsupported ()) !required in
    let pending = Hashtbl.create 4 and label = ref !next in
    let register arity body = match Hashtbl.find_opt pending (arity, body) with
    | Some (name, _) -> name
    | None ->
      let code = first_code + 1 + Hashtbl.length table + Hashtbl.length pending in
      if code >= 2048 then unsupported ();
      let name = Printf.sprintf "$tuple%d" code in
      Hashtbl.add pending (arity, body) (name, code); name in
    let fresh_label () =
      if !label >= 4096 then unsupported ();
      let result = !label in incr label; result in
    let net = Net.create ~fresh_label in
    let root, input, output = Net.lam net in
    Net.wire net input Era;
    let env = Array.make !arity (fun _ -> unsupported ()) in
    let products = ref [] in
    let rec unpack value emit next = match value with
      | Scalar (Variable index) -> env.(index) <- emit; next ()
      | Product (left, right) ->
          products := (value, emit) :: !products;
          let uses = ref [] and others = ref [] in
          unpack left (fun port -> uses := port :: !uses) (fun () ->
            unpack right (fun port -> others := port :: !others) next);
          if !uses <> [] || !others <> [] then begin
            let select, first, second = Net.select net in
            emit select;
            Net.distribute net first !uses; Net.distribute net second !others
          end
      | _ -> unsupported () in
    Lower.abstract net (List.length args) [] (fun terms target ->
      let rec flatten remaining target = match remaining with
        | [] -> boundary net register env !products body target
        | (value, emit) :: rest ->
            if List.memq value gates then begin
              let node, handler, result = Net.node net in
              emit (Case (1, node));
              Net.wire net result target;
              Lower.lambda net (fun payload target ->
                unpack value payload (fun () -> flatten rest target)) handler
            end else unpack value emit (fun () -> flatten rest target) in
      flatten (List.combine inputs (List.rev terms)) target) output;
    templates.(key) <- Some image.(key);
    if Hashtbl.length pending = 0 then unsupported ();
    let graph = Net.finish net root in
    image.(key) <- graph;
    next := !label;
    Hashtbl.iter (fun (arity, body) (name, code) ->
      Hashtbl.add table name (code, { group = code; arity; body })) pending