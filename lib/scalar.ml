type expr =
  | Variable of int
  | Constant of int
  | Binary of Primitive.op * expr * expr
  | Branch of expr * expr * expr
  | Let of expr * expr
  | Call of int * expr list

type func = { group : int; arity : int; body : expr }

exception Unsupported of string
let reject message = raise (Unsupported message)

module Vars = Set.Make (Int)

let rec total = function
  | Variable _ | Constant _ -> true
  | Binary (_, left, right) | Let (left, right) -> total left && total right
  | Branch (test, yes, no) -> total test && total yes && total no
  | Call _ -> false

let rec demand ?guarded expr =
  let demand = demand ?guarded in
  match expr with
  | Variable index -> Vars.singleton index
  | Constant _ -> Vars.empty
  | Binary (_, left, right) -> Vars.union (demand left) (demand right)
  | Branch (condition, yes, no) ->
      Vars.union (demand condition) (Vars.inter (demand yes) (demand no))
  | Call (code, args) when guarded = Some code ->
      if not (List.for_all total args) then reject "recursive argument may be skipped";
      Vars.empty
  | Call (_, args) -> List.fold_left (fun vars arg -> Vars.union vars (demand arg)) Vars.empty args
  | Let (value, body) ->
      let uses = demand body and inputs = demand value in
      let outer = Vars.map pred (Vars.remove 0 uses) in
      if Vars.mem 0 uses then Vars.union inputs outer
      else if total value then outer else reject "a local call may be skipped"

let specialized_demand image callers key code arity body =
  let open Pine in
  match body with
  | Branch (Binary (Eq, Variable index, Constant literal), yes, no) ->
      let strict branch =
        Vars.cardinal (Vars.add index (demand ~guarded:code branch)) = arity in
      let on_equal = strict yes and on_other = strict no in
      let rec arguments slots node position =
        if position = arity then true else match slots.(2 * node + 1) with
        | App next ->
            (position <> arity - index - 1 ||
              match slots.(2 * next) with
              | Num value -> if value = literal then on_equal else on_other
              | _ -> false) && arguments slots next (position + 1)
        | _ -> false in
      let safe caller =
        let graph : Pine.definition = image.(caller) in
        graph.root <> Ref key && not (Array.mem (Ref key) graph.slots) &&
        List.for_all (function
          | Ref target, App node when target = key -> arguments graph.slots node 0
          | left, right -> left <> Ref key && right <> Ref key) graph.redexes in
      (on_equal || on_other) && callers <> [] && List.for_all safe callers
  | _ -> false

let scalar_operator (op : Operators.t) = match op.left, op.right, op.result with
  | Float, (Float | Int | Ignored), (Float | Bool | Int)
  | Int, Ignored, Float -> true
  | _ -> false

let integer_op : Pine.operator -> Primitive.op option = function
  | Add -> Some Add | Sub -> Some Sub | Mul -> Some Mul | Div -> Some Div
  | Rem -> Some Rem | Eq -> Some Eq | Lt -> Some Lt
  | _ -> None

let operation : Pine.operator -> Primitive.op = function
  | Native name ->
      (match Operators.find_opt name with
       | Some op when scalar_operator op -> Native name
       | _ -> reject ("external operator " ^ name))
  | op -> (match integer_op op with Some op -> op | None -> reject "non-scalar operator")

let read_graph ?(shared = false) ?(require_all = true) ~resolve ~arity (graph : Pine.definition) =
  let open Pine in
  let slots = graph.slots in
  let nodes = Array.length slots / 2 in
  let principal = Array.make nodes (Era, Era) in
  let index port peer = match port with
    | (App node | Opr (_, node) | Dup (_, node)) -> principal.(node) <- port, peer
    | _ -> () in
  Array.iteri (fun slot port -> index port (Slot slot)) slots;
  List.iter (fun (left, right) -> index left right; index right left) graph.redexes;
  let used = Array.make nodes false in
  let claim node =
    if used.(node) then reject "shared or cyclic expression";
    used.(node) <- true in
  let first node = slots.(2 * node) and second node = slots.(2 * node + 1) in
  let variables = Array.make (Array.length slots) None in
  let rec bind depth slot = match slots.(slot) with
    | Dup (_, node) -> claim node; bind depth (2 * node); bind depth (2 * node + 1)
    | _ -> variables.(slot) <- Some depth in
  let rec value depth = function
    | Num number -> Constant number
    | Slot slot ->
        (match variables.(slot) with
        | Some level when level < depth -> Variable (depth - level - 1)
        | _ when slot mod 2 = 1 ->
            let node = slot / 2 in
            claim node;
            let read = value depth in
            (match principal.(node) with
            | Opr (Swi, _), test ->
                (match first node with
                | Pair pair -> claim pair; Branch (read test, read (second pair), read (first pair))
                | _ -> reject "non-scalar switch")
            | Opr (op, _), left ->
                Binary (operation op, read left, read (first node))
            | App _, Lam binder ->
                claim binder;
                let init = read (first node) in
                bind depth (2 * binder);
                Let (init, value (depth + 1) (second binder))
            | App _, fn -> call depth [read (first node)] fn
            | _ -> reject "non-scalar expression")
        | _ -> reject "non-scalar expression")
    | _ -> reject "non-scalar expression"
  and call depth args = function
    | Slot slot when slot mod 2 = 1 ->
        let node = slot / 2 in
        claim node;
        (match principal.(node) with
        | App _, Ref index when first node = Era ->
            let code, count = resolve index in
            if List.length args <> count then reject "partial application";
            Call (code, args)
        | App _, fn -> call depth (value depth (first node) :: args) fn
        | _ -> reject "indirect or polymorphic call")
    | _ -> reject "indirect or polymorphic call" in
  let rec bindings depth node body =
    if not shared || node = nodes then value depth body else
    match principal.(node) with
    | Dup _, (Slot slot as source) when not used.(node) && slot mod 2 = 1 ->
        let init = value depth source in
        if not (total init) then reject "shared call";
        claim node; bind depth (2 * node); bind depth (2 * node + 1);
        Let (init, bindings (depth + 1) (node + 1) body)
    | _ -> bindings depth (node + 1) body in
  let rec parameters depth = function
    | Lam node when depth < arity ->
        claim node; bind depth (2 * node); parameters (depth + 1) (second node)
    | port when depth = arity -> bindings depth 0 port
    | _ -> reject "not an explicit function body" in
  match graph.root with
  | Lam root when first root = Era ->
      claim root;
      let body = parameters 0 (second root) in
      if not (Array.for_all Fun.id used) then reject "unrecognized graph nodes";
      if require_all && Vars.cardinal (demand body) <> arity then reject "not all arguments are always demanded";
      body
  | _ -> reject "not a function graph"

let first_code = List.fold_left (fun next (op : Operators.t) -> max next (op.code + 1)) 64 Operators.all

let invoke net name args =
  let emit = Lower.operator net (Pine.Native name) in
  match args with
  | [arg] -> emit arg (Pine.Net.wire net (Pine.Num 0))
  | last :: rest ->
      let args = List.rev rest in
      emit (List.fold_left (Lower.operator net (Pine.Native "$pack")) (List.hd args) (List.tl args)) last
  | [] -> assert false

let wrapper name arity =
  let open Pine in
  let net = Net.create ~fresh_label:(fun () -> assert false) in
  let root, input, output = Net.lam net in
  Net.wire net input Era;
  Lower.abstract net arity [] (invoke net name) output;
  Net.finish net root

type mapping = Invariant | Indexed | Indexed_pair
type reduction = { mapper : int; combine : Primitive.op; mapping : mapping; limit : int; prefix : int }

let reductions table image =
  let wrappers = Array.map (fun (graph : Pine.definition) ->
    Array.find_map (function
      | Pine.Opr (Native name, _) ->
          (match Hashtbl.find_opt table name with
           | Some (_, fn) as entry when fn.arity <= 3 && graph = wrapper name fn.arity -> entry
           | _ -> None)
      | _ -> None) graph.slots) image in
  Array.mapi (fun key (graph : Pine.definition) ->
    let resolve target =
      if target = key then -1, 3 else match wrappers.(target) with
      | Some (code, fn) -> code, fn.arity
      | None -> reject "non-native mapper" in
    try
      let self, arity, body = match wrappers.(key) with
        | Some (code, fn) -> code, fn.arity, fn.body
        | None when List.exists (fun (left, right) -> left = Pine.Ref key || right = Pine.Ref key) graph.redexes ->
            -1, 3, read_graph ~require_all:false ~resolve ~arity:3 graph
        | None -> reject "not recursive" in
      match body with
      | Branch (Binary (Eq, Binary (Lt, Constant limit, Variable 1), Constant 0),
                Variable 0, Call (target, args)) when self = target ->
          let args = match arity, args with
            | 3, Variable 2 :: rest -> rest
            | 2, rest -> rest
            | _ -> reject "changed prefix" in
          (match args with
           | [Binary (Sub, Variable 1, Constant 1);
              Binary ((Add | Mul | Native ("FADD" | "FMUL")) as combine, Variable 0, Call (mapper, inputs))]
             when mapper <> self ->
               let mapping, prefix = match arity, inputs with
                 | 2, [Variable 1] -> Indexed, 0
                 | 2, [Constant value] -> Invariant, value
                 | 2, [Constant value; Variable 1] -> Indexed_pair, value
                 | 3, [Variable 2] -> Invariant, 0
                 | 3, [Variable 2; Variable 1] -> Indexed_pair, 0
                 | _ -> reject "unsupported mapper arguments" in
               Some { mapper; combine; mapping; limit; prefix }
           | _ -> None)
      | _ -> None
    with Unsupported _ -> None) image

let components (instances : Instance.t array) process =
  let size = Array.length instances in
  let order = Array.make size (-1) and low = Array.make size 0 in
  let active = Array.make size false and stack = Stack.create () and next = ref 0 in
  let rec visit key =
    order.(key) <- !next; low.(key) <- !next; incr next;
    Stack.push key stack; active.(key) <- true;
    Array.iter (fun child ->
      if order.(child) = -1 then begin
        visit child;
        low.(key) <- min low.(key) low.(child)
      end else if active.(child) then low.(key) <- min low.(key) order.(child)
    ) instances.(key).references;
    if low.(key) = order.(key) then begin
      let rec pop acc =
        let child = Stack.pop stack in
        active.(child) <- false;
        if child = key then key :: acc else pop (child :: acc) in
      let keys = pop [] in
      if key <> 0 then process keys
    end in
  visit 0

let extract ?report ?products table imports origins (instances : Instance.t array) (image : Pine.image) =
  let member key = match fst origins.(key) with
    | Some (Template.Export name) -> Imports.member imports name
    | _ -> reject "local graph" in
  let name key = Core.display_name (member key).name in
  let codes = Array.make (Array.length instances) None in
  let callers = Array.make (Array.length instances) [] in
  Array.iteri (fun caller (instance : Instance.t) ->
    Array.iter (fun target ->
      if caller <> target then callers.(target) <- caller :: callers.(target)) instance.references) instances;
  let removed key position =
    List.exists (fun (param, value) -> param.Specialize.position = position && not (Specialize.retained value)) (snd origins.(key)) in
  let check key =
    let entry = member key in
    if fst entry.dependent <> [] then reject "polymorphic definition";
    let rec signature position count = function
      | Types.Arr (_, rest) when removed key position -> signature (position + 1) count rest
      | Arr ((Int | Float | Bool), rest) -> signature (position + 1) (count + 1) rest
      | Arr (String, _) -> reject "string parameter"
      | Arr (Arr _, _) -> reject "function parameter"
      | Arr _ -> reject "non-scalar parameter"
      | Int | Float | Bool ->
          if count = 0 then reject "no scalar parameters";
          if count <> instances.(key).arity then reject "not an explicit function body"
      | String -> reject "string result"
      | _ -> reject "non-scalar result" in
    signature 0 0 entry.signature in
  let rec remaining key position = function
    | Core.Arr (arg, rest) ->
        let result = remaining key (position + 1) rest in
        if removed key position then result
        else if List.exists (fun (param, value) -> param.Specialize.position = position &&
          match value with Specialize.Arithmetic (_, None) -> true | _ -> false)
          (snd origins.(key)) then Core.Arr (Core.Int, result)
        else Core.Arr (arg, result)
    | result -> result in
  let describe emit outcome key =
    let entry = member key in
    match outcome, snd origins.(key) with
    | None, (_ :: _ as bindings) ->
        let rec literal position ty value = match ty with
          | Types.Arr (_, rest) when position > 0 -> literal (position - 1) rest value
          | Arr (Float, _) -> string_of_float (Primitive.float_value value)
          | Arr (Bool, _) -> string_of_bool (value <> 0)
          | _ -> string_of_int value in
        let callback = function
          | _, Specialize.Callback (Template.Export symbol) -> Core.display_name symbol
          | _, Callback (Local _) -> "local"
          | _, Partial _ -> "partial"
          | _, Arithmetic (_, _) -> "arithmetic"
          | _, Product (tag, _, _) -> "constructor " ^ string_of_int tag
          | param, Constant value -> literal param.Specialize.position entry.signature value in
        let label = name key ^ "[" ^ String.concat ", " (List.map callback bindings) ^ "]" in
        emit label (remaining key 0 (snd entry.dependent)) None
    | _ -> emit (name key) (snd entry.dependent) outcome in
  components instances (fun keys ->
    let base = first_code + 1 + Hashtbl.length table in
    let outcome = try
      if base + List.length keys > 2048 then reject "native operator limit reached";
      List.iteri (fun offset key -> check key; codes.(key) <- Some (base + offset)) keys;
      let functions = List.mapi (fun offset key ->
        let arity = instances.(key).arity in
        let resolve target =
          match codes.(target) with
          | Some code -> code, instances.(target).arity
          | None -> reject ("call to graph function " ^ name target) in
          let body = read_graph ~require_all:false ~resolve ~arity image.(key) in
          if Vars.cardinal (demand body) <> arity &&
             not (List.length keys = 1 && specialized_demand image callers.(key) key base arity body)
          then reject "not all arguments are always demanded";
        key, base + offset, { group = base; arity; body }) keys in
      List.iter (fun (key, code, fn) ->
        let symbol = Printf.sprintf "$scalar%d" code in
        Hashtbl.add table symbol (code, fn);
        image.(key) <- wrapper symbol fn.arity) functions;
      None
    with Unsupported reason ->
      List.iter (fun key -> codes.(key) <- None) keys;
        match keys, products with
        | [key], Some extract when List.for_all (function
            | _, Specialize.Constant _ -> true | _ -> false) (snd origins.(key)) ->
          (try
             let entry = member key in
             if not entry.tuple_only then reject reason;
             let params, ty = entry.dependent in
             extract codes key (params, remaining key 0 ty); None
           with Unsupported _ -> Some reason)
        | _ -> Some (if List.length keys > 1 then "recursive group: " ^ reason else reason) in
    Option.iter (fun emit -> List.iter (describe emit outcome) keys) report)

let fused ?report table imports origins image (key, (source, sink, position)) =
  let signature index =
    let entry = match fst origins.(index) with
      | Some (Template.Export name) -> Imports.member imports name
      | _ -> reject "local graph" in
    if fst entry.dependent <> [] then reject "polymorphic fusion";
    let rec split pos args = function
      | Types.Arr (arg, rest) ->
          let removed = List.exists (fun (param, value) -> param.Specialize.position = pos &&
            not (Specialize.retained value)) (snd origins.(index)) in
          split (pos + 1) (if removed then args else arg :: args) rest
      | result -> Core.display_name entry.name, List.rev args, result in
    split 0 [] entry.signature in
  let scalar = function
    | Types.Int -> Core.Int | Float -> Float | Bool -> Bool
    | _ -> reject "non-scalar fusion boundary" in
  try
    let producer, inputs, _ = signature source and consumer, params, result = signature sink in
    let args = List.filteri (fun index _ -> index <> position) params @ inputs in
    let ty = List.fold_right (fun arg rest -> Core.Arr (scalar arg, rest)) args (scalar result) in
    let arity = List.length args and code = first_code + 1 + Hashtbl.length table in
    if arity = 0 || code >= 2048 then reject "unsupported fused entry";
    let resolve target = if target = key then code, arity else reject "external graph call" in
    let body = read_graph ~shared:true ~resolve ~arity image.(key) in
    let symbol = Printf.sprintf "$scalar%d" code in
    Hashtbl.add table symbol (code, { group = code; arity; body });
    image.(key) <- wrapper symbol arity;
    Option.iter (fun emit -> emit (consumer ^ "(" ^ producer ^ ")") ty None) report
  with Unsupported _ -> ()

let regions table image =
  let open Pine in
  let kernels = Hashtbl.create 8 in
  let intern body = match Hashtbl.find_opt kernels body with
    | Some symbol -> Some symbol
    | None ->
        let code = first_code + 1 + Hashtbl.length table in
        if code >= 2048 then None else
        let symbol = Printf.sprintf "$region%d" code in
        Hashtbl.add kernels body symbol;
        Hashtbl.add table symbol (code, { group = code; arity = 1; body });
        Some symbol in
  let fuse graph =
    let operand node = graph.slots.(2 * node) in
    let output node = 2 * node + 1 in
    let step = function
      | Opr (op, node) ->
          (match operand node, integer_op op with
          | Num literal, Some primitive -> Some (node, primitive, literal)
          | _ -> None)
      | _ -> None in
    let removed = Array.make (Array.length graph.slots / 2) false in
    let internal = Array.make (Array.length removed) false in
    Array.iter (fun port -> match step port with
      | Some (node, _, _) ->
          (match step graph.slots.(output node) with
          | Some (next, _, _) -> internal.(next) <- true
          | None -> ())
      | None -> ()) graph.slots;
    let slots = Array.copy graph.slots in
    let rec collect count nodes body (node, op, literal) =
      let body = Binary (op, body, Constant literal) in
      match step graph.slots.(output node) with
      | Some next when count < 64 -> collect (count + 1) (node :: nodes) body next
      | None when count >= 3 -> Some (node, nodes, body)
      | _ -> None in
    Array.iteri (fun input port -> match step port with
      | Some ((first, _, _) as start) when not internal.(first) ->
          (match collect 1 [] (Variable 0) start with
          | Some (last, nodes, body) ->
              Option.iter (fun symbol ->
                List.iter (fun node -> removed.(node) <- true) nodes;
                slots.(input) <- Opr (Native symbol, last);
                slots.(2 * last) <- Num 0) (intern body)
          | None -> ())
      | _ -> ()) graph.slots;
    if Array.exists Fun.id removed then
      fst (Specialize.compact ~relabel:false { graph with slots } removed)
    else graph in
  Array.map fuse image

let opcode table name = if name = "$pack" then first_code else match Hashtbl.find_opt table name with
  | Some (code, _) -> code
  | None -> (Operators.find name).code