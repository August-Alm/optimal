type expr =
  | Variable of int
  | Constant of int
  | Binary of Primitive.op * expr * expr
  | Branch of expr * expr * expr
  | Let of expr * expr
  | Call of int * expr list

type func = { group : int; arity : int; body : expr }

exception Unsupported

module Vars = Set.Make (Int)

let rec total = function
  | Variable _ | Constant _ -> true
  | Binary (_, left, right) | Let (left, right) -> total left && total right
  | Branch (test, yes, no) -> total test && total yes && total no
  | Call _ -> false

let rec demand = function
  | Variable index -> Vars.singleton index
  | Constant _ -> Vars.empty
  | Binary (_, left, right) -> Vars.union (demand left) (demand right)
  | Branch (condition, yes, no) ->
      Vars.union (demand condition) (Vars.inter (demand yes) (demand no))
  | Call (_, args) -> List.fold_left (fun vars arg -> Vars.union vars (demand arg)) Vars.empty args
  | Let (value, body) ->
      let uses = demand body and inputs = demand value in
      let outer = Vars.map pred (Vars.remove 0 uses) in
      if Vars.mem 0 uses then Vars.union inputs outer
      else if total value then outer else raise Unsupported

let parameters (definition : Terms.definition) =
  let rec collect count signature body = match signature, body with
    | Types.Arr ((Int | Bool), result), Terms.Lam ((Int | Bool), rest) ->
        collect (count + 1) result rest
    | (Int | Bool), _ when count > 0 -> count, body
    | _ -> raise Unsupported in
  collect 0 definition.signature definition.body

let analyze ~base ~resolve definitions =
  let members = List.map parameters definitions |> Array.of_list in
  let rec value : Terms.expr -> expr = function
    | Var index -> Variable index
    | Literal (Int number) -> Constant number
    | Literal (Bool flag) -> Constant (Bool.to_int flag)
    | Binary (Native _, _, _) -> raise Unsupported
    | Binary (op, left, right) -> Binary (op, value left, value right)
    | If (test, yes, no) -> Branch (value test, value yes, value no)
    | Bind ((Int | Bool), init, body) -> Let (value init, value body)
    | App _ as call ->
        let rec collect args = function
          | Terms.App (fn, arg) -> collect (value arg :: args) fn
          | Recur index -> apply (base + index, fst members.(index)) args
          | Ref (offset, index, []) -> apply (resolve offset index) args
          | _ -> raise Unsupported
        and apply (code, arity) args =
          if List.length args <> arity then raise Unsupported;
          Call (code, args) in
        collect [] call
    | _ -> raise Unsupported in
  Array.to_list members |> List.map (fun (arity, term) ->
    let body = value term in
    if Vars.cardinal (demand body) <> arity then raise Unsupported;
    { group = base; arity; body })

let first_code = List.fold_left (fun next (op : Operators.t) -> max next (op.code + 1)) 64 Operators.all

let wrapper name (definition : Terms.definition) arity =
  let rec pack index =
    if index = arity - 1 then Terms.Var index
    else Terms.Binary (Native "$pack", pack (index + 1), Var index) in
  let call = if arity = 1 then Terms.Binary (Native name, Var 0, Literal (Int 0))
    else Terms.Binary (Native name, pack 1, Var 0) in
  let rec bind = function
    | Terms.Lam (ty, body) -> Terms.Lam (ty, bind body)
    | _ -> call in
  bind definition.body

let specialize table known names imports (group : Terms.group) =
  let base = first_code + 1 + Hashtbl.length table in
  let resolve offset index =
    let name = List.nth (fst (List.nth imports offset)) index in
    match Hashtbl.find_opt known name with Some target -> target | None -> raise Unsupported in
  try
    if group.arity <> 0 || base + List.length names > 2048 then raise Unsupported;
    let functions = analyze ~base ~resolve group.members in
    List.mapi (fun index (fn : func) ->
      let code = base + index in
      let name = Printf.sprintf "$scalar%d" code in
      Hashtbl.add known (List.nth names index) (code, fn.arity);
      Hashtbl.add table name (code, fn);
      wrapper name (List.nth group.members index) fn.arity) functions
  with Unsupported -> List.map (fun (member : Terms.definition) -> member.body) group.members

let opcode table name = if name = "$pack" then first_code else match Hashtbl.find_opt table name with
  | Some (code, _) -> code
  | None -> (Operators.find name).code