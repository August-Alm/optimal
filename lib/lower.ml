open Pine

type term = port -> unit

let lambda net body target =
  let principal, binder, result = Net.lam net in
  Net.wire net principal target;
  let uses = ref [] in
  let variable port = uses := port :: !uses in
  body variable result;
  Net.distribute net binder (List.rev !uses)

let apply net fn arg target =
  let principal, input, output = Net.app net in
  Net.wire net output target;
  fn principal;
  arg input

let rec abstract net count env body =
  if count = 0 then body env
  else lambda net (fun v -> abstract net (count - 1) (v :: env) body)

let layout count =
  if count > 4095 then raise (Types.Error "PINE supports at most 4095 constructors per type")

let tree net tag fields target =
  let fields = Array.of_list fields in
  let rec build tag start count target =
    if count = 1 then fields.(start) target else
    let node, left, right = Net.node net in
    Net.wire net (if tag = 0 then Pair node else Tagged (tag, node)) target;
    let half = count / 2 in
    build 0 start half left;
    build 0 (start + half) (count - half) right in
  build tag 0 (Array.length fields) target

let unpack net count payload body =
  let rec split count source =
    if count = 1 then [source] else
    let principal, left, right = Net.select net in
    Net.wire net principal source;
    split (count / 2) left @ split (count - count / 2) right in
  let ports = split (max 2 count) payload in
  let uses = List.map (fun _ -> ref []) ports in
  let variables = List.map (fun targets port -> targets := port :: !targets) uses in
  body (List.rev (List.take count variables));
  List.iter2 (fun port targets -> Net.distribute net port (List.rev !targets)) ports uses

let operator net op left right target =
  let index, operand, output = Net.node net in
  Net.wire net output target;
  right operand;
  left (Opr (op, index))

let world_operator name =
  let net = Net.create ~fresh_label:(fun () -> assert false) in
  let index, inputs, payload = List.assoc name Ast.world_operators in
  let body = abstract net (List.length inputs) [] (fun args -> lambda net (fun token ->
    let args = List.fold_left (operator net Push) token (List.rev args) in
    operator net Call args (Net.wire net (Num index)))) in
  let world = Core.Data ("Io.world", []) in
  let domains = inputs @ [world] in
  let ty = List.fold_right (fun dom cod -> Core.Arr (dom, cod)) domains
    (Core.Product [world; Product [Int; payload]]) in
  let parameters = List.map (fun _ -> false) domains in
  let root, input, output = Net.lam net in
  Net.wire net input Era;
  body output;
  ty, Template.{ dependencies = [||]; parameters; dispatch = []; fans = 0; graph = Net.finish net root }

let binary net (op : Primitive.op) left right =
  let emit = operator net in
  let negate value = emit Eq value (Net.wire net (Num 0)) in
  match op with
  | Native name -> emit (Native name) left right
  | Add -> emit Add left right
  | Sub -> emit Sub left right
  | Mul -> emit Mul left right
  | Div -> emit Div left right
  | Rem -> emit Rem left right
  | Eq -> emit Eq left right
  | Ne -> negate (emit Eq left right)
  | Lt -> emit Lt left right
  | Gt -> emit Lt right left
  | Ge -> negate (emit Lt left right)
  | Le -> negate (emit Lt right left)

let definition ~io ~float_result net decls resolve expression =
  let rec uses index : Terms.expr -> int = function
    | Var (pos, _) -> Bool.to_int (index = pos)
    | Impossible | Literal _ | Recur _ | Ref _ -> 0
    | Lam (_, _, body) -> uses (index + 1) body
    | Bind (_, _, init, body) -> uses index init + uses (index + 1) body
    | Binary (_, left, right) | App (left, right) -> uses index left + uses index right
    | If (test, yes, no) -> uses index test + uses index yes + uses index no
    | Con (_, _, _, fields) -> List.fold_left (fun sum field -> sum + uses index field) 0 fields
    | CasesOnData (value, _, arms, family) ->
        List.fold_left2 (fun sum fields arm -> sum + uses (index + List.length fields) arm)
          (uses index value) decls.(family).Types.constructors arms in
  let select env fields test alternatives choice target =
    let routed = List.filter_map (fun (index, ty) -> match ty with
      | Types.Data _ when uses index test = 0 &&
          List.for_all (fun (offset, arm) -> uses (index + offset) arm = 1) alternatives -> Some index
      | _ -> None) (List.mapi (fun index ty -> index, ty) fields) in
    let arm emit =
      let rec route env = function
        | [] -> emit env
        | index :: rest -> lambda net (fun variable ->
            route (List.mapi (fun pos prev -> if pos = index then variable else prev) env) rest) in
      route env routed in
    let branch = choice arm in
    List.fold_left (fun fn index -> apply net fn (List.nth env index)) branch routed target in
  let rec lower ?(bound = []) (env : term list) (expr : Terms.expr) target =
    let emit = lower env in
    let reference group member =
      let entry = Net.wire net (Ref (resolve group member)) in
      apply net entry (Net.wire net Era) target
    in
    match expr with
    | Impossible -> Net.wire net Era target
    | Literal (Int value | Float value) -> Net.wire net (Num value) target
    | Literal (Bool value) -> Net.wire net (Num (Bool.to_int value)) target
    | Literal Unit -> Net.wire net (Num 0) target
    | Literal (String bytes) -> Net.wire net (Buf bytes) target
    | Binary (op, left, right) -> binary net op (emit left) (emit right) target
    | If (condition, yes, no) ->
        select env bound condition [0, yes; 0, no] (fun arm ->
          let branches port =
            let pair, zero, nonzero = Net.pair net in
            Net.wire net pair port;
            arm (fun locs -> lower locs no) zero;
            arm (fun locs -> lower locs yes) nonzero in
          operator net Swi (emit condition) branches) target
    | Terms.Var (index, _) -> List.nth env index target
    | Recur member -> reference None member
    | Ref (group, member, _) -> reference (Some group) member
    | Lam _ ->
        let rec parameters fields = function
          | Terms.Lam (_, ty, body) -> parameters (ty :: fields) body
          | body -> bind env fields body in
        parameters [] expr target
    | App (fn, arg) -> apply net (emit fn) (emit arg) target
    | Bind (_, ty, value, body) -> apply net (bind env [ty] body) (emit value) target
    | Con (family, _, tag, fields) ->
        let count = List.length decls.(family).Types.constructors in
        layout count;
        let empty = Net.wire net Era in
        let fields = match List.map emit fields with
          | [] -> [empty; empty] | [field] -> [field; empty] | fields -> fields in
        tree net (if count = 1 then 0 else tag + 1) fields target
    | CasesOnData (scrutinee, _, branches, family) ->
        let rows = decls.(family).Types.constructors in
        let alternatives = List.map2 (fun fields body -> List.length fields, body) rows branches in
        let candidates = if List.length rows > 1 then bound else [] in
        select env candidates scrutinee alternatives (fun arm ->
          let handler fields branch target =
            let principal, payload, result = Net.lam net in
            Net.wire net principal target;
            unpack net (List.length fields) payload (fun args ->
              arm (fun locs -> lower ~bound:(List.rev fields) (args @ locs) branch) result) in
          fun result ->
            let count = List.length rows in
            layout count;
            let node, handlers, output = Net.node net in
            emit scrutinee (Case (count, node));
            if count = 0 then Net.wire net handlers Era
            else tree net 0 (List.map2 handler rows branches) handlers;
            Net.wire net output result) target
  and bind env fields body =
    abstract net (List.length fields) env (fun locs -> lower ~bound:fields locs body)
  in
  let root, input, output = Net.lam net in
  if io then apply net (lower [] expression) (Net.wire net input) output
  else begin
    Net.wire net input Era;
    if float_result then operator net FloatResult (lower [] expression) (Net.wire net (Num 0)) output
    else lower [] expression output
  end;
  Net.finish net root

let template ?(io = false) ?(float_result = false) decls target expression =
  let dependencies = Hashtbl.create 8 and ordered = Queue.create () in
  let resolve group member =
    let key = target group member in
    match Hashtbl.find_opt dependencies key with
    | Some index -> index
    | None ->
        let index = Queue.length ordered in
        Queue.add key ordered;
        Hashtbl.add dependencies key index;
        index
  in
  let fans = ref 0 in
  let fresh_label () = let index = !fans in incr fans; index in
  let graph = definition ~io ~float_result (Net.create ~fresh_label) decls resolve expression in
  let rec parameters = function
    | Terms.Lam (_, domain, body) -> (match domain with Types.Arr _ -> true | _ -> false) :: parameters body
    | _ -> [] in
  let rec dispatch = function
    | Terms.Lam (_, _, body) -> dispatch body
    | CasesOnData (Var (0, _), _, _, family) -> List.map List.length decls.(family).Types.constructors
    | _ -> [] in
  Template.{ dependencies = Array.of_seq (Queue.to_seq ordered); parameters = parameters expression;
             dispatch = dispatch expression;
             fans = !fans; graph }