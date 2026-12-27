open Sine

type term = port -> unit

let lambda net body target =
  let principal, binder, result = Net.con net in
  Net.wire net principal target;
  let uses = ref [] in
  let variable port = uses := port :: !uses in
  body variable result;
  Net.distribute net binder (List.rev !uses)

let apply net fn arg target =
  let principal, input, output = Net.con net in
  Net.wire net output target;
  fn principal;
  arg input

let rec abstract net count env body =
  if count = 0 then body env
  else lambda net (fun v -> abstract net (count - 1) (v :: env) body)

let construct net count tag fields =
  abstract net count [] (fun handlers ->
    let selected = List.nth handlers (count - tag - 1) in
    List.fold_left (apply net) selected fields)

let operator net op left right target =
  let index, operand, output = Net.node net in
  Net.wire net output target;
  right operand;
  left (Opr (op, index))

let world_operator name =
  let net = Net.create ~fresh_label:(fun () -> assert false) in
  let number value = Net.wire net (Num value) in
  let transition index first second = lambda net (fun token ->
    let push = operator net Push in
    let args = push (push token first) second in
    let pair, updated, result = Net.con net in
    operator net Call args (number index) pair;
    construct net 1 0 [Net.wire net updated; Net.wire net result]) in
  let world = Core.Data ("Io.world", []) in
  let returns value = Core.Arr (world, Product [world; value]) in
  let ty, body, parameters = match name with
    | "STDIN" -> returns Core.String, transition 1 (number 0) (number 4096), [false]
    | "STDOUT" | "STDERR" ->
        let descriptor = if name = "STDOUT" then 1 else 2 in
        Core.Arr (String, returns Int), lambda net (transition 0 (number descriptor)), [false; false]
      | "WRITE_FILE" ->
        Core.Arr (String, Arr (String, returns Int)),
        lambda net (fun path -> lambda net (transition 4 path)), [false; false; false]
    | _ -> raise (Types.Error ("unknown IO operator " ^ name)) in
  let root, input, output = Net.con net in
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

let definition ~io net decls resolve expression =
  let rec lower (env : term list) (expr : Terms.expr) target =
    let emit = lower env in
    let reference group member =
      let entry = Net.wire net (Ref (resolve group member)) in
      apply net entry (Net.wire net Era) target
    in
    match expr with
    | Impossible -> Net.wire net Era target
    | Literal (Int value) -> Net.wire net (Num value) target
    | Literal (Bool value) -> Net.wire net (Num (Bool.to_int value)) target
    | Literal Unit -> Net.wire net (Num 0) target
    | Literal (String bytes) -> Net.wire net (Buf bytes) target
    | Binary (op, left, right) -> binary net op (emit left) (emit right) target
    | If (condition, yes, no) ->
        let branches port =
          let pair, zero, nonzero = Net.con net in
          Net.wire net pair port;
          emit no zero;
          emit yes nonzero
        in
        operator net Swi (emit condition) branches target
    | Terms.Var index -> List.nth env index target
    | Recur member -> reference None member
    | Ref (group, member, _) -> reference (Some group) member
    | Lam (_, body) -> lambda net (fun v -> lower (v :: env) body) target
    | App (fn, arg) -> apply net (emit fn) (emit arg) target
    | Bind (_, value, body) ->
        let fn = lambda net (fun v -> lower (v :: env) body) in
        apply net fn (emit value) target
    | Con (family, _, tag, fields) ->
        let count = List.length decls.(family).Types.constructors in
        let ctor = abstract net (List.length fields) [] (fun args ->
          construct net count tag (List.rev args)) in
        List.fold_left (apply net) ctor (List.map emit fields) target
    | CasesOnData (scrutinee, _, branches, family) ->
        let arm fields branch =
          abstract net (List.length fields) env (fun locs -> lower locs branch)
        in
        let arms = List.map2 arm decls.(family).Types.constructors branches in
        List.fold_left (apply net) (emit scrutinee) arms target
  in
  let root, input, output = Net.con net in
  if io then begin
    let unwrap = lambda net Fun.id in
    let run = apply net (lower [] expression) unwrap in
    let final = lambda net (fun token -> lambda net (fun _ -> token)) in
    apply net (apply net run (Net.wire net input)) final output
  end else begin
    Net.wire net input Era;
    lower [] expression output
  end;
  Net.finish net root

let template ?(io = false) decls target expression =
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
  let graph = definition ~io (Net.create ~fresh_label) decls resolve expression in
  let rec parameters = function
    | Terms.Lam (domain, body) -> (match domain with Types.Arr _ -> true | _ -> false) :: parameters body
    | _ -> [] in
  let rec dispatch = function
    | Terms.Lam (_, body) -> dispatch body
    | CasesOnData (Var 0, _, _, family) -> List.map List.length decls.(family).Types.constructors
    | _ -> [] in
  Template.{ dependencies = Array.of_seq (Queue.to_seq ordered); parameters = parameters expression;
             dispatch = dispatch expression;
             fans = !fans; graph }