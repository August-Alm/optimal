open Core
open Indices

type globals = (string * (string list * ty)) list

let instance env parameters args ty =
  let params = zip "type application" parameters args in
  Substitution.apply ~params [] (annotation { env with params = parameters; locals = [] } ty)

let shape = function
  | Data (name, args) -> name, args, []
  | Indexed (name, args, indices) -> name, args, indices
  | _ -> fail "expected a data family"

let declaration env owner tag = match owner with
  | Some name -> find "family" name env.families
  | None ->
      match List.filter (fun (_, decl) -> List.mem_assoc tag decl.constructors) env.families with
      | [_, decl] -> decl
      | _ -> fail "unknown or ambiguous constructor %s" tag

let rule decl tag = match List.assoc_opt tag decl.rules with
  | Some rule -> rule
  | None -> [], Data (decl.family, List.map (fun name -> Param name) decl.params)

let instantiate env (decl : data_decl) args locals ty =
  let params = zip decl.family decl.params args in
  let builtin name = if List.mem_assoc name env.families then None else primitive name in
  Substitution.apply ~params ~builtin ~binder:(fun _ -> fresh env "$") locals ty

let rec as_index env = function
  | Name (name, []) -> let _, _, value = find "index" name env.locals in value
  | Con ((_, tag), _, _, fields) -> Constructor (tag, List.map (as_index env) fields)
  | _ -> fail "dependent argument must be a variable or constructor; bind this expression with let"

let close env variables ty =
  let solutions = List.map (fun key ->
    let value = normal env (Variable key) in
    if value = Variable key then fail "cannot infer erased index; provide it explicitly with braces";
    key, value) variables in
  Substitution.apply solutions ty

let expression initial (globals : globals) recursive value expected =
  let rec infer ?expected env (expr : expr) : checked_expr * ty =
    let value, actual = elaborate expected env expr in
    Option.iter (fun ty -> equal env ty actual) expected;
    value, Option.value expected ~default:actual
  and elaborate expected env expr =
    let visit = infer env and ann = annotation env in
    match expr with
    | Impossible -> fail "unexpected impossible branch"
    | Literal (Int _ as value) -> Literal value, Int
    | Literal (Bool _ as value) -> Literal value, Bool
    | Literal Unit -> Literal Unit, Unit
    | Name (name, args) ->
        let ty = match List.assoc_opt name env.locals with
          | Some (Erased, _, _) -> fail "erased index %s used computationally" name
          | Some (Relevant, ty, _) -> if args <> [] then fail "local type application"; ty
          | None ->
              match List.assoc_opt name recursive with
              | Some ty -> if args <> [] then fail "recursive type application"; ty
              | None ->
                  let params, ty = find "value" name globals in
                  instance env params (List.map ann args) ty in
        Name (name, args), ty
    | Binary (op, left, right) ->
        let left, dom, result = match op with
          | Primitive.Eq | Ne ->
              let left, dom = visit left in
                if dom <> Int && dom <> Bool then fail "expected integer or boolean operands";
                left, dom, Bool
              | Add | Sub | Mul | Div | Rem -> fst (infer ~expected:Int env left), Int, Int
              | Lt | Le | Gt | Ge -> fst (infer ~expected:Int env left), Int, Bool in
        let right, _ = infer ~expected:dom env right in
        Binary (op, left, right), result
    | If (cond, yes, no) ->
        let cond, _ = infer ~expected:Bool env cond in
        let yes, ty = infer ?expected env yes in
        let no, _ = infer ~expected:ty env no in
        If (cond, yes, no), ty
    | Lam (name, dom, body) | Ghost (name, dom, body) ->
        let mode = match expr with Lam _ -> Relevant | _ -> Erased in
        let domain = ann dom and key = fresh env "$" in
        if mode = Erased then sort env domain;
        let codomain = match expected with
          | Some (Arr (dom, cod)) when mode = Relevant -> equal env dom domain; Some cod
          | Some (Pi (kind, var, dom, cod)) when mode = kind ->
              equal env dom domain; Some (Substitution.apply [var, Variable key] cod)
          | _ -> None in
        let body, result = infer ?expected:codomain (bind env name mode domain (Variable key)) body in
        if mode = Erased then Ghost (name, dom, body), Pi (mode, key, domain, result)
        else Lam (name, dom, body),
          (if mentions key result then Pi (mode, key, domain, result) else Arr (domain, result))
    | Inst (fn, arg) ->
        let fn, ty = visit fn in
        (match ty with
         | Pi (Erased, key, dom, cod) -> Inst (fn, arg), Substitution.apply [key, term env dom arg] cod
         | _ -> fail "expected an erased product")
    | App (fn, arg) ->
        let fn, ty = visit fn in
        let rec apply pending = function
          | Pi (Erased, key, _, cod) ->
              let meta = fresh env "?" in
              apply (meta :: pending) (Substitution.apply [key, Variable meta] cod)
          | Pi (Relevant, key, dom, cod) ->
              let arg, _ = infer ~expected:dom env arg in
              let result = if mentions key cod then Substitution.apply [key, as_index env arg] cod else cod in
                arg, close env pending result
              | Arr (dom, cod) ->
                let arg, _ = infer ~expected:dom env arg in
                arg, close env pending cod
          | _ -> fail "expected a function" in
        let arg, result = apply [] ty in
        App (fn, arg), result
    | Bind (name, ty, value, body) ->
        let value, domain = infer ?expected:(Option.map ann ty) env value in
        let key = fresh env "$" in
        let body, result = infer ?expected (bind env name Relevant domain (Variable key)) body in
        let result = if mentions key result then Substitution.apply [key, as_index env value] result else result in
        Bind (name, domain, value, body), result
    | Con ((owner, tag), args, indices, fields) ->
        let decl = declaration env owner tag in
        let locals, result = rule decl tag in
        let args' = List.map ann args in
        let pending = ref [] in
        let bindings = if indices = [] then List.map (fun (name, _) ->
          let key = fresh env "?" in pending := key :: !pending; name, Variable key) locals
          else zip tag locals indices |> List.map (fun ((name, sort), value) -> name, term env sort value) in
        let inst = instantiate env decl args' bindings in
        let fields = zip tag (find "constructor" tag decl.constructors) fields |> List.map (fun (ty, field) ->
          fst (infer ~expected:(inst ty) env field)) in
        Con ((Some decl.family, tag), args, indices, fields), close env !pending (inst result)
    | Match (owner, scrutinee, result, arms) ->
        let scrutinee, ty = visit scrutinee in
        let motive = ref (match result with Some ty -> Some (ann ty) | None -> expected) in
        let family, args, indices = shape ty in
        let decl = find "family" family env.families in
        if Option.fold ~none:false ~some:((<>) family) owner then fail "wrong match family";
        let remaining = ref arms in
        let branch (tag, fields) =
          let local = fork env in
          let locals, target = rule decl tag in
          let bindings = List.map (fun (name, _) -> name, Variable (fresh local "$")) locals in
          let inst = instantiate local decl args bindings in
          let _, _, produced = shape (inst target) in
          let variables = List.map (fun _ -> Variable (fresh env "$")) fields in
          let reachable = try
            List.iter2 (unify ~refine:true local) produced indices;
            (match scrutinee with
             | Name (name, []) when indices = [] && List.mem_assoc name env.locals ->
                 let _, _, value = List.assoc name env.locals in
                 unify ~refine:true local value (Constructor (tag, variables))
             | _ -> ());
            true
          with Clash -> false in
          let key = Some family, tag in
          match !remaining with
          | ((qualifier, name), ghosts, names, body) :: rest when name = tag ->
              if not reachable then fail "impossible alternative %s" tag;
              if Option.fold ~none:false ~some:((<>) family) qualifier then fail "wrong pattern family";
              remaining := rest;
              distinct (ghosts @ names);
              let local = if ghosts = [] then local else
                List.fold_left (fun ctx (name, (var, value)) ->
                  bind ctx name Erased (List.assoc var locals) value) local (zip tag ghosts bindings) in
              let local = List.fold_left2 (fun ctx (name, ty) value ->
                bind ctx name Relevant (inst ty) value) local (zip tag names fields) variables in
              let body, actual = infer ?expected:!motive local body in
              if !motive = None then begin
                let candidate = List.fold_left (fun ty -> function
                  | Variable key as var when mentions key ty ->
                      Substitution.apply [key, normal local var] ty
                  | _ -> ty) actual (List.map snd bindings @ variables) in
                List.iter (function
                  | Variable key when mentions key candidate -> fail "pattern index escapes match; annotate the result"
                  | _ -> ()) (List.map snd bindings @ variables);
                motive := Some candidate
              end;
              key, ghosts, names, body
          | _ when not reachable -> key, [], List.mapi (fun number _ -> "$unused" ^ string_of_int number) fields, Impossible
          | _ -> fail "missing or out-of-order alternative %s" tag in
        let arms = List.map branch decl.constructors in
        if !remaining <> [] then fail "unexpected match alternative";
        let ty = match !motive with Some ty -> ty | None -> fail "empty match needs a result type" in
        Match (Some family, scrutinee, ty, arms), ty
  in
  let expected = annotation initial expected in
  fst (infer ~expected initial value)

let group env globals (source : group) =
  let env = { env with params = source.params } in
  let recursive = List.map (fun member -> member.name, annotation env member.signature) source.members in
  let members = List.map (fun member ->
    { member with body = expression (fork env) globals recursive member.body member.signature }) source.members in
  { source with members }

let program declarations groups main result =
  let env = create declarations in
  let globals, groups = List.fold_left_map (fun globals source ->
    let checked = group env globals source in
    let entries = List.map (fun member -> member.name, (source.params, member.signature)) source.members in
    entries @ globals, checked) [] groups in
  groups, expression env globals [] main result