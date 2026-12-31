open Types
open Infer

type expr =
  | Impossible
  | Literal of Primitive.literal
  | Binary of Primitive.op * expr * expr
  | If of expr * expr * expr
  | Var of int * origin option
  | Ref of int * int * ty list
  | Recur of int
  | Lam of origin option * ty * expr
  | App of expr * expr
  | Bind of origin option * ty * expr * expr
  | Con of int * ty list * int * expr list
  | CasesOnData of expr * ty * expr list * int

type definition = { signature : ty; body : expr }
type group = { arity : int; members : definition list }
type importer = state -> int -> typ list -> typ list
let no_imports _ _ _ = raise (Error "unknown group")
type scope = { state : state; params : typ list; recursive : typ list; imports : group list;
               linked : importer }
type mode = Global | Local
type entry = Binder of mode * typ * origin option | Restrict of (typ * Ranks.restriction)
type context = entry list

let variable state (ctx : context) index origin =
  let rec find thresholds names index = function
    | [] -> raise (Error "unbound variable")
    | Restrict threshold :: rest -> find (threshold :: thresholds) names index rest
    | Binder (mode, ty, binder) :: rest ->
        if index <> 0 then
          let names = match binder with None -> names | Some name -> (ty.id, name) :: names in
          find thresholds names (index - 1) rest
        else begin
          if mode = Local then
            List.iter (fun (threshold, restriction) ->
              let reason = match origin with
                | None -> Ranks.Structural
                | Some use -> Ranks.Capture (use, restriction, names) in
              Ranks.le ~reason state.ranks threshold.id ty.id) thresholds;
          ty
        end
  in
  find [] [] index ctx

let rec select library index = match library with
  | [] -> raise (Error "unknown group")
  | group :: older -> if index = 0 then group, older else select older (index - 1)

let annotation scope = instantiate scope.state scope.params

let rec check scope mode ctx expr expected = match expr, expected.shape with
  | Lam (origin, ann, body), Arrow (dom, cod) ->
      unify scope.state (annotation scope ann) dom;
        check scope mode (Binder (mode, dom, origin) :: ctx) body cod
      | Bind (origin, ann, value, body), _ ->
        let ctx = bind scope mode ctx origin ann value in
      check scope mode ctx body expected
  | Con (family, args, tag, fields), Slot _ ->
      unify scope.state (annotation scope (Data (family, args))) expected;
      fields_at scope ctx expected tag fields
  | _ -> unify scope.state (infer scope mode ctx expr) expected

and infer scope mode ctx = function
  | Impossible -> raise (Error "unreachable marker outside match arm")
  | Literal (Int value) -> Primitive.check value; fresh scope.state Integer
  | Literal (Float _) -> fresh scope.state Floating
  | Literal (Bool _) -> fresh scope.state Boolean
  | Literal Unit -> fresh scope.state Singleton
  | Literal (String _) -> fresh scope.state Buffer
  | Binary (op, left, right) ->
      let left = infer scope mode ctx left and right = infer scope mode ctx right in
      let shape = match op, left.shape, right.shape with
        | Primitive.Native name, first, second ->
          let op = Operators.find name in
          let scalar = function Operators.String -> Buffer | Float -> Floating | Bool -> Boolean | Int | Ignored -> Integer in
          if first <> scalar op.left || second <> scalar op.right then raise (Error "invalid external operands");
          scalar op.result
        | (Primitive.Eq | Ne), Boolean, Boolean -> Boolean
        | (Add | Sub | Mul | Div | Rem), Integer, Integer -> Integer
        | (Eq | Ne | Lt | Le | Gt | Ge), Integer, Integer -> Boolean
        | _ -> raise (Error "invalid primitive operands")
      in
      fresh scope.state shape
  | If (condition, yes, no) ->
      let condition = infer scope mode ctx condition in
      (match condition.shape with Boolean -> () | _ -> raise (Error "if requires bool"));
      let threshold = fresh scope.state Atom in
      let branches = Restrict (threshold, Conditional) :: ctx in
      let result = infer scope Local branches yes in
      Ranks.equal scope.state.ranks threshold.id result.id;
      Ranks.le ~reason:Condition scope.state.ranks result.id condition.id;
      check scope Local branches no result;
      result
  | Var (index, origin) -> variable scope.state ctx index origin
  | Recur member -> lookup "unknown recursive member" scope.recursive member
  | Ref (index, member, args) ->
      let params = List.map (annotation scope) args in
      let rec resolve offset = function
        | [] -> scope.linked scope.state offset params
        | group :: older when offset = 0 -> instance ~linked:scope.linked scope.state older group params
        | _ :: older -> resolve (offset - 1) older
      in
      lookup "unknown member" (resolve index scope.imports) member
  | Lam (origin, ann, body) ->
      let dom = annotation scope ann in
      let cod = infer scope mode (Binder (mode, dom, origin) :: ctx) body in
      arrow scope.state dom cod
  | App (fn, arg) ->
      (match (infer scope mode ctx fn).shape with
      | Arrow (dom, cod) -> restricted scope ctx Ranks.Argument arg dom; cod
       | _ -> raise (Error "expected function"))
    | Bind (origin, ann, value, body) ->
      let ctx = bind scope mode ctx origin ann value in
      infer scope mode ctx body
  | Con (family, args, tag, fields) ->
      let ty = annotation scope (Data (family, args)) in
      fields_at scope ctx ty tag fields;
      ty
  | CasesOnData (scrutinee, ann, branches, family) ->
      let data = infer scope mode ctx scrutinee in
      let slot = layout data in
      if slot.family <> family then raise (Error "match family");
      if List.length branches <> Array.length slot.rows then raise (Error "branch count");
      let result = annotation scope ann in
      Ranks.le ~reason:Scrutinee scope.state.ranks result.id data.id;
      List.iteri (fun tag branch ->
        let fields = row scope.state data tag in
        let ctx = List.fold_left (fun ctx ty -> Binder (Local, ty, None) :: ctx)
          (Restrict (result, Match) :: ctx) fields in
        if branch <> Impossible then check scope Local ctx branch result) branches;
      result

and restricted scope ctx reason expr ty = check scope Local (Restrict (ty, reason) :: ctx) expr ty

and bind scope mode ctx origin ann value =
  let ty = annotation scope ann in
  restricted scope ctx (Ranks.Initializer origin) value ty;
  Binder (mode, ty, origin) :: ctx

and fields_at scope ctx ty tag fields =
  let types = row scope.state ty tag in
  if List.length fields <> List.length types then raise (Error "field count");
  List.iter2 (restricted scope ctx Ranks.Field) fields types

and instance ?(linked = no_imports) state imports group params =
  if List.length params <> group.arity then raise (Error "group arity");
  let recursive = List.map (fun member -> instantiate state params member.signature) group.members in
  let scope = { state; params; recursive; imports; linked } in
  List.iter2 (fun member ty -> check scope Local [] member.body ty) group.members recursive;
  recursive

let check_program ?(linked = no_imports) decls library main result =
  let state = create decls in
  let scope = { state; params = []; recursive = []; imports = library; linked } in
  let ty = annotation scope result in
  check scope Global [] main ty;
  state, ty

let admit ?(linked = no_imports) decls library main result =
  let state, ty = check_program ~linked decls library main result in
  solve state ty

let admits decls library main result =
  try ignore (admit decls library main result); true with Error _ -> false

type environment = { locals : thunk list; owner : definition list; older : group list }
and thunk = { expr : expr; env : environment }
type value = Closure of expr * environment | Constructor of int * int * thunk list
           | Scalar of Primitive.literal
type tree = Node of int * int * tree list | Leaf of Primitive.literal

let rec eval fuel { expr; env } =
  if fuel <= 0 then raise (Error "out of fuel");
  let run env expr = eval (fuel - 1) { expr; env } in
  let delay expr = { expr; env } in
  let enter owner older member =
    let definition = lookup "unknown member" owner member in
    run { locals = []; owner; older } definition.body
  in
  match expr with
  | Impossible -> raise (Error "reached an impossible branch")
  | Literal value -> Scalar value
  | Binary (op, left, right) ->
      (match run env left, run env right with
       | Scalar first, Scalar second -> Scalar (Primitive.eval op first second)
       | _ -> raise (Error "expected primitive operands"))
  | If (condition, yes, no) ->
      (match run env condition with
       | Scalar (Bool selected) -> run env (if selected then yes else no)
       | _ -> raise (Error "if requires bool"))
  | Var (index, _) -> eval (fuel - 1) (lookup "unbound variable" env.locals index)
  | Ref (index, member, _) ->
      let group, older = select env.older index in
      enter group.members older member
  | Recur member -> enter env.owner env.older member
  | Lam (_, _, body) -> Closure (body, env)
  | App (fn, arg) ->
      (match run env fn with
       | Closure (body, captured) ->
           run { captured with locals = delay arg :: captured.locals } body
      | _ -> raise (Error "expected function"))
  | Bind (_, _, value, body) -> run { env with locals = delay value :: env.locals } body
  | Con (family, _, tag, fields) -> Constructor (family, tag, List.map delay fields)
  | CasesOnData (scrutinee, _, branches, family) ->
      (match run env scrutinee with
       | Constructor (actual, tag, fields) when actual = family ->
           run { env with locals = List.rev_append fields env.locals }
             (lookup "missing branch" branches tag)
       | _ -> raise (Error "match family"))

let observe ~fuel library main =
  let rec force fuel thunk = match eval fuel thunk with
    | Scalar value -> Leaf value
    | Closure _ -> raise (Error "function is not observable")
    | Constructor (family, tag, fields) -> Node (family, tag, List.map (force (fuel - 1)) fields)
  in
  let env = { locals = []; owner = []; older = library } in
  try Some (force fuel { expr = main; env }) with Error _ -> None