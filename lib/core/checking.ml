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

let instantiate env (decl : data_decl) args locals ty =
  let params = zip decl.family decl.params args in
  let builtin name = if List.mem_assoc name env.families then None else primitive name in
  Substitution.apply ~params ~builtin ~binder:(fun _ -> fresh env "$") locals ty

let visible_record visible decl =
  decl.labels <> [] && Option.fold ~none:true ~some:(List.mem decl.family) visible

let record_fields env visible family args =
  let decl = find "record" family env.families in
  if not (visible_record visible decl) then fail "%s is not a visible record" family;
  let _, domains, _ = constructor_parts (find "record constructor" "$record" decl.constructors) in
  zip family decl.labels (List.map (instantiate env decl args []) domains)

let rec as_index env = function
  | Name (name, []) -> let _, _, value = find "index" name env.locals in value
  | Con ((_, tag), _, _, fields) -> Constructor (tag, List.map (as_index env) fields)
  | App _ as expr ->
      let rec call args = function
        | App (fn, arg) -> call (as_index env arg :: args) fn
        | Name (name, []) when not (List.mem_assoc name env.locals) ->
            ignore (zip name (total env name).inputs args);
            Call (name, args)
        | _ -> fail "bind this dependent argument with let" in
      call [] expr
  | _ -> fail "dependent argument must be a variable, constructor or total call; bind this expression with let"

let close env variables ty =
  let solutions = List.map (fun key ->
    let value = normal env (Variable key) in
    if value = Variable key then fail "cannot infer erased index; provide it explicitly with braces";
    key, value) variables in
  Substitution.apply solutions ty

let rec specialize ty expr =
  let visit = specialize ty in
  match expr with
  | (Literal _ | Impossible) as value -> value
  | Name (name, args) -> Name (name, List.map ty args)
  | Lam (name, dom, body) -> Lam (name, ty dom, visit body)
  | Ghost (name, dom, body) -> Ghost (name, ty dom, visit body)
  | App (fn, arg) -> App (visit fn, visit arg)
  | Inst (fn, arg) -> Inst (visit fn, arg)
  | Binary (op, left, right) -> Binary (op, visit left, visit right)
  | If (cond, yes, no) -> If (visit cond, visit yes, visit no)
  | Bind (name, ann, value, body) -> Bind (name, ty ann, visit value, visit body)
  | Tuple (ann, fields) -> Tuple (ty ann, List.map visit fields)
  | Unpack (names, value, ann, body) -> Unpack (names, visit value, ty ann, visit body)
  | Con (tag, args, indices, fields) -> Con (tag, List.map ty args, indices, List.map visit fields)
  | Match (owner, value, ann, arms) ->
      let arm (tag, ghosts, names, body) = tag, ghosts, names, visit body in
      Match (owner, visit value, ty ann, List.map arm arms)
  | Do _ | Lambda _ | Record _ | Project _ -> fail "unexpected unchecked expression"

let expression initial (globals : globals) recursive value expected =
  let initial = { initial with solutions = ref [] } in
  let holes = ref [] in
  let unknown env origin =
    let key = fresh env "?type" in
    holes := (key, origin) :: !holes;
    Param key in
  let type_arguments env origin params = function
    | [] -> List.map (fun _ -> unknown env origin) params
    | args -> List.map (annotation env) args in
  let scoped outer env keys result =
    List.iter (fun (key, origin) ->
      let ty = head env (Param key) in
      if List.exists (fun index -> mentions index ty) keys then
        fail "local index escapes through inferred type of %s" origin) outer;
    resolve env result in
  let rec infer ?expected env (expr : expr) : checked_expr * ty =
    Source.expression expr (fun () ->
    let expected = Option.map (head env) expected in
    let goal = match expected with Some (Param key) when flexible key -> None | _ -> expected in
    let value, actual = elaborate goal env expr in
    Option.iter (fun ty -> equal env ty actual) expected;
    value, head env (Option.value expected ~default:actual))
  and elaborate expected env expr =
    let visit = infer env and ann = annotation env in
    match expr with
    | Impossible -> fail "unexpected impossible branch"
    | Do _ -> fail "do blocks require module elaboration"
    | Literal (Int _ as value) -> Literal value, Int
    | Literal (Float _ as value) -> Literal value, Float
    | Literal (Bool _ as value) -> Literal value, Bool
    | Literal Unit -> Literal Unit, Unit
    | Literal (String bytes) -> Literal (String bytes), String
    | Name (name, args) ->
        let args, ty = match List.assoc_opt name env.locals with
          | Some (Erased, _, _) -> fail "erased index %s used computationally" name
          | Some (Relevant, ty, _) -> if args <> [] then fail "local type application"; [], ty
          | None ->
              match List.assoc_opt name recursive with
              | Some ty -> if args <> [] then fail "recursive type application"; [], ty
              | None ->
                  let params, ty = find "value" name globals in
                  let args = type_arguments env name params args in
                  args, instance env params args ty in
        Name (name, args), ty
      | Binary (Native "$neg", value, _) ->
          let value, domain = infer ?expected env value in
          (match head env domain with
           | Float -> Binary (Native "FSUB", Literal (Float (Primitive.float_bits (-0.))), value), Float
           | _ -> equal env Int domain; Binary (Sub, Literal (Int 0), value), Int)
      | Binary (Native name as op, left, right) ->
          let operator = Operators.find name in
          let left, _ = infer ~expected:(scalar operator.left) env left in
          let right, _ = infer ~expected:(scalar operator.right) env right in
          Binary (op, left, right), scalar operator.result
    | Binary (op, left, right) ->
          let arithmetic = match op with Add | Sub | Mul | Div | Rem -> true | _ -> false in
          let hint = match expected with Some (Int | Float) when arithmetic -> expected | _ -> None in
          let left, domain = infer ?expected:hint env left in
          let right, _ = infer ~expected:domain env right in
          let op, domain = match head env domain with
            | Float -> Primitive.Native (Primitive.float_op op), Float
            | Bool when op = Eq || op = Ne -> op, Bool
            | _ -> equal env Int domain; op, Int in
          Binary (op, left, right), (if arithmetic then domain else Bool)
    | If (cond, yes, no) ->
        let cond, _ = infer ~expected:Bool env cond in
        let yes, ty = infer ?expected env yes in
        let no, _ = infer ~expected:ty env no in
        If (cond, yes, no), ty
    | Lam (name, _, body) | Ghost (name, _, body) | Lambda (name, body) ->
      let mode, domain = match expr with
        | Ghost (_, dom, _) -> Erased, ann dom
        | Lam (_, dom, _) -> Relevant, ann dom
        | _ -> Relevant, (match expected with
          | Some (Arr (dom, _) | Pi (Relevant, _, dom, _)) -> dom
          | _ -> unknown env name) in
      let key = fresh env "$" in
        if mode = Erased then sort env domain;
        let codomain = match expected with
          | Some (Arr (dom, cod)) when mode = Relevant -> equal env dom domain; Some cod
          | Some (Pi (kind, var, dom, cod)) when mode = kind ->
              equal env dom domain; Some (Substitution.apply [var, Variable key] cod)
          | _ -> None in
        let outer = !holes in
        let body, result = infer ?expected:codomain (bind env name mode domain (Variable key)) body in
        let result = scoped outer env [key] result in
        if mode = Erased then Ghost (name, domain, body), Pi (mode, key, domain, result)
        else Lam (name, domain, body),
          (if mentions key result then Pi (mode, key, domain, result) else Arr (domain, result))
    | Inst (fn, arg) ->
        let fn, ty = visit fn in
        (match ty with
         | Pi (Erased, key, dom, cod) -> Inst (fn, arg), Substitution.apply [key, term env dom arg] cod
         | _ -> fail "expected an erased product")
    | App _ ->
        let rec spine args = function
          | App (fn, arg) -> spine (arg :: args) fn
          | head -> head, args in
        let rec apply ty args = match args, head env ty with
          | [], _ ->
            Option.iter (fun goal -> equal env goal ty) expected;
            [], [], ty
          | _, Pi (Erased, key, _, cod) ->
              let meta = fresh env "?" in
            let values, pending, result = apply (Substitution.apply [key, Variable meta] cod) args in
            values, meta :: pending, result
          | arg :: rest, Pi (Relevant, key, dom, cod) ->
              let arg, _ = infer ~expected:dom env arg in
              let result = if mentions key cod then Substitution.apply [key, as_index env arg] cod else cod in
            let values, pending, ty = apply result rest in
            arg :: values, pending, ty
          | arg :: rest, Arr (dom, cod) ->
            let check () = fst (infer ~expected:dom env arg) in
            let arg, (values, pending, result) = match arg, head env dom with
            | Lambda _, (Arr _ | Pi (Relevant, _, _, _)) ->
              let tail = apply cod rest in check (), tail
            | _ -> let value = check () in value, apply cod rest in
            arg :: values, pending, result
            | _ :: _, Param key when flexible key ->
              let arrow = Arr (unknown env "argument", unknown env "result") in
              equal env ty arrow;
              apply arrow args
            | _ -> fail "expected a function" in
        (match spine [] expr with
         | Con (tag, types, indices, fields), args ->
             elaborate expected env (Con (tag, types, indices, fields @ args))
         | fn, args ->
           let fn, ty = visit fn in
           let values, pending, result = apply ty args in
           List.fold_left (fun fn arg -> App (fn, arg)) fn values, close env pending result)
    | Bind (name, ty, value, body) ->
        let value, domain = infer ?expected:(Option.map ann ty) env value in
        let key = fresh env "$" in
        let outer = !holes in
        let body, result = infer ?expected (bind env name Relevant domain (Variable key)) body in
        let result = scoped outer env [key] result in
        let result = if mentions key result then Substitution.apply [key, as_index env value] result else result in
        Bind (name, domain, value, body), result
    | Record (visible, fields) ->
        let labels = List.map fst fields in
        distinct labels;
        let family, args = match expected with
          | Some (Data (family, args)) -> family, args
          | Some _ -> fail "record literal requires a record type"
          | None ->
              let matches (_, decl) = visible_record visible decl &&
                List.sort String.compare labels = List.sort String.compare decl.labels in
              match List.filter matches env.families with
              | [family, { params = []; _ }] -> family, []
              | [] -> fail "no visible record has these fields"
              | _ -> fail "ambiguous or generic record literal; annotate its type" in
        let domains = record_fields env visible family args in
        List.iter (fun label -> if not (List.mem_assoc label domains) then
          fail "unknown field %s in %s" label family) labels;
        let values = List.map (fun (label, domain) ->
          fst (infer ~expected:domain env (find "record field" label fields))) domains in
        Con ((Some family, "$record"), args, [], values), Data (family, args)
    | Project (visible, value, label) ->
        let value, ty = visit value in
        let family, args = match ty with
          | Data (family, args) -> family, args
          | _ -> fail "expected a record for .%s" label in
        let fields = record_fields env visible family args in
        let result = find "record field" label fields in
        let names = List.map (fun (field, _) -> "$field." ^ field) fields in
        let arm = (Some family, "$record"), [], names, Name ("$field." ^ label, []) in
        Match (Some family, value, result, [arm]), result
    | Tuple (_, fields) ->
        if List.length fields < 2 then fail "a tuple requires at least two fields";
        let components = match expected with
          | Some (Product types) -> zip "tuple" types fields |> List.map (fun (ty, field) ->
              infer ~expected:ty env field)
          | Some _ -> fail "expected a non-tuple value"
          | None -> List.map visit fields in
        let fields, types = List.split components in
        let ty = Product types in
        Tuple (ty, fields), ty
    | Unpack (names, value, result, body) ->
        let value, ty = visit value in
        let types = match ty with Product fields -> fields | _ -> fail "expected a tuple" in
        distinct names;
        let keys = List.map (fun _ -> fresh env "$") names in
        let local = List.fold_left2 (fun ctx (name, ty) key ->
          bind ctx name Relevant ty (Variable key)) env (zip "tuple pattern" names types) keys in
        let expected = match result with None -> expected | Some ty -> Some (ann ty) in
        let outer = !holes in
        let body, ty = infer ?expected local body in
        let ty = scoped outer local keys ty in
        if List.exists (fun key -> mentions key ty) keys then fail "tuple index escapes pattern";
        Unpack (names, value, ty, body), ty
    | Con ((owner, tag), args, indices, fields) ->
        let decl = declaration env owner tag in
        let signature = find "constructor" tag decl.constructors in
        let locals, domains, result = constructor_parts signature in
        let args = match args, expected with
          | [], Some (Data (family, types) | Indexed (family, types, _))
            when family = decl.family -> types
          | _ -> type_arguments env tag decl.params args in
        let abstract = indices = [] && locals <> [] && fields = [] &&
          (match expected with None | Some (Pi (Erased, _, _, _)) -> true | _ -> false) in
        let pending = ref [] in
        let bindings = if abstract then List.map (fun (name, _) -> name, Variable (fresh env "$")) locals
          else if indices = [] then List.map (fun (name, _) ->
          let key = fresh env "?" in pending := key :: !pending; name, Variable key) locals
          else zip tag locals indices |> List.map (fun ((name, sort), value) -> name, term env sort value) in
        let inst = instantiate env decl args bindings in
        let supplied, missing = List.take (List.length fields) domains, List.drop (List.length fields) domains in
        let fields = zip tag supplied fields |> List.map (fun (ty, field) ->
          fst (infer ~expected:(inst ty) env field)) in
        let missing = List.map (fun ty -> fresh env "$field", inst ty) missing in
        let values = fields @ List.map (fun (name, _) -> Name (name, [])) missing in
        let body = Con ((Some decl.family, tag), args, indices, values) in
        let body, ty = List.fold_right (fun (name, domain) (body, ty) ->
          Lam (name, domain, body), Arr (domain, ty)) missing (body, inst result) in
        if abstract then
          List.fold_right2 (fun (_, sort) (_, key) (body, ty) ->
            match key with
            | Variable name -> Ghost (name, sort, body), Pi (Erased, name, sort, ty)
            | _ -> assert false) locals bindings (body, ty)
        else begin
          if !pending <> [] then Option.iter (fun goal -> equal env goal ty) expected;
          body, close env !pending ty
        end
    | Match (owner, scrutinee, result, arms) ->
        let scrutinee, ty = visit scrutinee in
        let motive = ref (match result with Some ty -> Some (ann ty) | None -> expected) in
        let family, args, indices = shape ty in
        let decl = find "family" family env.families in
        if Option.fold ~none:false ~some:((<>) family) owner then fail "wrong match family";
        let named, fallback = match List.rev arms with
          | ((_, "_"), [], [], body) :: rest -> List.rev rest, Some body
          | _ -> arms, None in
        let used = ref false and remaining = ref named in
        let branch (tag, signature) =
          let local = fork env in
          let locals, fields, target = constructor_parts signature in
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
            let unused = List.mapi (fun number _ -> "$unused" ^ string_of_int number) fields in
            (match !remaining, fallback with
             | ((_, name), _, _, _) :: _, _ when name = tag -> ()
             | _, Some body when reachable ->
               used := true;
               remaining := (key, [], unused, body) :: !remaining
             | _ -> ());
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
              let outer = !holes in
              let body, actual = infer ?expected:!motive local body in
              let indices = List.map snd bindings @ variables in
              let keys = List.filter_map (function Variable key -> Some key | _ -> None) indices in
              let actual = scoped outer local keys actual in
              if !motive = None then begin
                let candidate = List.fold_left (fun ty -> function
                  | Variable key as var when mentions key ty ->
                      Substitution.apply [key, normal local var] ty
                  | _ -> ty) actual indices in
                List.iter (function
                  | Variable key when mentions key candidate -> fail "pattern index escapes match; annotate the result"
                  | _ -> ()) indices;
                motive := Some candidate
              end;
              key, ghosts, names, body
          | _ when not reachable -> key, [], unused, Impossible
          | _ -> fail "missing or out-of-order alternative %s" tag in
        let arms = List.map branch decl.constructors in
        if !remaining <> [] then fail "unexpected match alternative";
        if Option.is_some fallback && not !used then fail "unreachable wildcard";
        let ty = match !motive with Some ty -> ty | None -> fail "empty match needs a result type" in
        Match (Some family, scrutinee, ty, arms), ty
  in
  let expected = annotation initial expected in
    let checked, _ = infer ~expected initial value in
    List.iter (fun (key, origin) ->
      if not (List.mem_assoc key !(initial.solutions)) then
        fail "cannot infer type for %s; add an annotation or explicit type arguments" origin) !holes;
    if !holes = [] then checked else specialize (resolve initial) checked

let group env globals (source : group) =
  let env = { env with params = source.params } in
  let recursive = List.map (fun member -> member.name,
    Source.definition member.name (fun () -> annotation env member.signature)) source.members in
  let members = List.map (fun member ->
    Source.definition member.name (fun () ->
      { member with body = expression (fork env) globals recursive member.body member.signature })) source.members in
  let checked = { source with members } in
  if checked.total then Total.check env checked;
  checked

let program declarations groups main result =
  let env = create declarations in
  let globals, groups = List.fold_left_map (fun globals source ->
    let checked = group env globals source in
    let entries = List.map (fun member -> member.name, (source.params, member.signature)) source.members in
    entries @ globals, checked) [] groups in
  groups, expression env globals [] main result