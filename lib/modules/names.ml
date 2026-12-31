open Ast
open Interface

let family scope name =
  let owner, key = owner scope name in
  find "type" key owner.types

let type_name scope name =
  if Option.is_some (primitive name) && not (List.mem_assoc name scope.types) then name
  else Source.protect ?span:(Source.identifier_span name) (fun () ->
    let context, key = owner scope name in
    match List.assoc_opt key context.types with
    | Some entry -> entry.declaration.family
    | None when Source.active () ->
        let builtins = if name = key then ["int"; "bool"; "unit"; "string"] else [] in
        Information.fail ~code:"E0202" ?help:(Information.did_you_mean key (builtins @ List.map fst context.types))
          ("unknown type " ^ name)
    | None -> Desugar.fail "unknown type %s" key)

let symbol scope name =
  let context, key = owner scope name in
  (find "value" key context.values).symbol

let ty scope =
  let expand name args indices =
    let key = type_name scope name in
    match primitive key with
    | Some scalar ->
        Desugar.arity name 0 args;
        Desugar.arity name 0 indices;
        scalar
    | None ->
        let entry = family scope name in
        match entry.expansion with
        | None -> if indices = [] then Data (key, args) else Indexed (key, args, indices)
        | Some body ->
            let decl = entry.declaration in
            let params = Indices.zip name decl.params args in
            let env = Indices.zip name (List.map fst decl.indices) indices in
            let serial = ref 0 in
            let binder _ = incr serial; "$alias" ^ string_of_int !serial in
            Substitution.apply ~params ~binder env body in
  Substitution.apply ~symbol:(symbol scope) ~expand []

let alias scope prefix (alias : Ast.alias) =
  Desugar.distinct "parameter" alias.parameters;
  Desugar.distinct "index" (List.map fst alias.binders);
  let binders = map_entries (ty scope) alias.binders in
  let body = ty scope alias.target in
  let declaration = { family = join prefix alias.key; params = alias.parameters;
                      indices = binders; labels = []; constructors = [] } in
  let structural () = { abstract = true; declaration; expansion = Some body } in
  let forward name args indices =
    if args <> List.map (fun key -> Param key) alias.parameters ||
       indices <> List.map (fun (key, _) -> Variable key) binders then structural ()
    else match primitive name with
      | Some _ when not (List.mem_assoc name scope.types) ->
          { abstract = true; declaration = { declaration with family = name }; expansion = None }
      | _ ->
          let entry = family scope name in
          Desugar.arity name (List.length entry.declaration.params) args;
          if List.map snd binders <> List.map snd entry.declaration.indices then
            Desugar.fail "index mismatch for alias %s" alias.key;
          if entry.expansion = None then entry else structural () in
  match alias.target with
  | Data (name, args) -> forward name args []
  | Indexed (name, args, indices) -> forward name args indices
  | _ -> structural ()

let declaration scope decl =
  { decl with indices = map_entries (ty scope) decl.indices;
              constructors = map_entries (ty scope) decl.constructors }

let constructor ~pattern scope explicit tags =
  if pattern && tags = [] && explicit = None then Desugar.fail "empty match requires a family";
  let qualified = List.find_map fst tags in
  let candidates = match (if explicit = None then qualified else explicit) with
    | Some name -> [family scope name]
    | None ->
        let scopes = List.filter_map (fun (_, tag) ->
          if String.contains tag '.' then Some (fst (owner scope tag)) else None) tags in
        List.map snd (match scopes with [] -> scope.types | first :: _ -> first.types)
  in
  let matches entry = not entry.abstract &&
    (not pattern || List.length tags <= List.length entry.declaration.constructors) &&
    List.for_all (fun (qualifier, tag) ->
    let context, short = owner scope tag in
    let key = entry.declaration.family in
        (match qualifier with Some name -> let item = family scope name in
          not item.abstract && item.declaration.family = key
     | None -> not (String.contains tag '.') || List.exists (fun (_, item) ->
         not item.abstract && item.declaration.family = key) context.types) &&
    List.mem_assoc short entry.declaration.constructors) tags in
  match List.filter matches candidates |> List.sort_uniq compare with
  | [entry] -> entry.declaration.family
  | [] -> Desugar.fail "unknown or hidden constructor"
  | _ -> Desugar.fail "ambiguous constructor: qualify its family"

let expression scope =
  let index = Substitution.index ~symbol:(symbol scope) (fun name -> Variable name) in
  let annotation = ty scope in
  let rec records scope =
    List.filter_map (fun (_, entry) ->
      if entry.abstract || entry.declaration.labels = [] then None
      else Some entry.declaration.family) scope.types @
    List.concat_map (fun (_, nested) -> records nested) scope.modules in
  let visible = lazy (Some (records scope)) in
  let rec visit locals expr =
    Source.expression expr (fun () -> Source.transfer expr (resolve locals expr))
  and resolve locals expr =
    let emit = visit locals in
    match expr with
    | Literal _ | Impossible -> expr
    | Do (name, body) ->
        let view = path scope name in
        List.iter (fun key ->
          let value = find ("operation in " ^ name) key view.values in
          match value.ty with
          | Arr _ | Pi _ -> ()
          | _ -> Desugar.fail "%s.%s must be a function" name key) ["bind"; "return"];
        emit body
    | Ghost (name, dom, body) -> Ghost (name, annotation dom, visit (name :: locals) body)
    | Inst (fn, arg) -> Inst (emit fn, index arg)
    | Name (name, args) ->
        let symbol = if List.mem name locals then name else
          let context, short = owner scope name in
          if Source.active () && not (List.mem_assoc short context.values) then begin
            let candidates = (if name = short then locals else []) @ List.map fst context.values in
            Information.fail ~code:"E0201" ?help:(Information.did_you_mean short candidates) ("unknown value " ^ name)
          end;
          (find "value" short context.values).symbol in
        Name (symbol, List.map annotation args)
    | App (fn, arg) -> App (emit fn, emit arg)
    | Record (_, fields) ->
      Record (Lazy.force visible, List.map (fun (label, value) -> label, emit value) fields)
    | Project (_, value, label) -> Project (Lazy.force visible, emit value, label)
    | Tuple (ann, fields) -> Tuple (Option.map annotation ann, List.map emit fields)
    | Unpack (names, value, ann, body) ->
      Unpack (names, emit value, Option.map annotation ann, visit (names @ locals) body)
    | Binary (op, left, right) -> Binary (op, emit left, emit right)
    | If (cond, yes, no) -> If (emit cond, emit yes, emit no)
    | Lam (name, dom, body) -> Lam (name, annotation dom, visit (name :: locals) body)
    | Lambda (name, body) -> Lambda (name, visit (name :: locals) body)
    | Bind (name, ann, value, body) -> Bind (name, Option.map annotation ann, emit value, visit (name :: locals) body)
    | Con (((qualifier, tag) as key), args, indices, fields) ->
        let family = constructor ~pattern:false scope qualifier [key] in
        Con ((Some family, snd (owner scope tag)), List.map annotation args, List.map index indices, List.map emit fields)
    | Match (explicit, scrutinee, result, arms) ->
        let tags = List.filter_map (function ((_, "_"), _, _, _) -> None | (tag, _, _, _) -> Some tag) arms in
        let family = constructor ~pattern:true scope explicit tags in
        let arm ((_, tag), indices, names, body) =
          (Some family, snd (owner scope tag)), indices, names, visit (indices @ names @ locals) body in
        Match (Some family, emit scrutinee, Option.map annotation result, List.map arm arms)
  in
  visit []