open Ast
open Interface

let bind name value entries =
  if List.mem_assoc name entries then Desugar.fail "duplicate component %s" name;
  (name, value) :: entries

let freshen prefix view =
  let types = Hashtbl.create 8 and values = Hashtbl.create 8 in
  let rec collect prefix scope =
    List.iter (fun (key, value) -> Hashtbl.replace values value.symbol (join prefix key)) scope.values;
    List.iter (fun (key, entry) -> Hashtbl.replace types entry.declaration.family (join prefix key)) scope.types;
    List.iter (fun (key, child) -> collect (join prefix key) child) scope.modules;
    Option.iter (fun (arg, _, result) -> collect (join prefix "$arg") arg;
      collect (join prefix "$result") result) scope.application
  in
  let lookup table key = Option.value (Hashtbl.find_opt table key) ~default:key in
  collect prefix view;
  rename (lookup values) (lookup types) view

let rec resolve ?(imported = []) scope prefix = function
  | Named name ->
      let context, key = owner scope name in
      freshen prefix (find "signature" key context.signatures)
  | Arrow (parameter, input, output) ->
      let arg = resolve scope (join prefix "$arg") input in
      let scope = { scope with modules = (parameter, arg) :: scope.modules } in
      let result = resolve scope (join prefix "$result") output in
      { empty with application = Some (arg, prefix, result) }
  | Sig specs ->
      let add current spec =
        let env = overlay current scope in
        match spec with
        | Export_signature key ->
          let view = find "signature" key scope.signatures in
          { current with signatures = bind key view current.signatures }
        | Export_module (key, target) ->
          let env = match List.assoc_opt key imported with
            | Some view when String.starts_with ~prefix:(key ^ ".") target ->
                { env with modules = (key, view) :: env.modules }
            | _ -> env in
          { current with modules = bind key (path env target) current.modules }
        | Export_alias alias ->
          { current with types = bind alias.key (Names.alias env prefix alias) current.types }
        | Value (key, parameters, annotation) ->
            Desugar.distinct "parameter" parameters;
          let symbol = join prefix key in
            Source.qualify key symbol;
          let ty = Source.protect ?span:(Source.declaration symbol) ~definition:key (fun () -> Names.ty env annotation) in
          let value = { symbol; parameters; ty } in
            { current with values = bind key value current.values }
        | Submodule (key, spec) ->
            let child = resolve env (join prefix key) spec in
            { current with modules = bind key child current.modules }
        | Abstract _ | Manifest _ ->
            let decl, abstract = match spec with
              | Abstract (family, params, indices) -> { family; params; indices; labels = []; constructors = [] }, true
              | Manifest decl -> decl, false
              | _ -> assert false in
            let entry = { declaration = { decl with family = join prefix decl.family }; abstract; expansion = None } in
            let env = { env with types = (decl.family, entry) :: env.types } in
            let entry = { entry with declaration = Names.declaration env entry.declaration } in
            { current with types = bind decl.family entry current.types }
      in
      List.fold_left add empty specs

let normalize params = Substitution.normalize params []

let check_aliases _scope expected actual = function
  | Sig specs -> List.iter (function
      | Export_alias alias ->
          let entry = find "required type" alias.key actual.types in
          let required = find "type" alias.key expected.types in
          if required.expansion = None && entry.declaration.family <> required.declaration.family then
            Desugar.fail "type %s is not an alias of %s" alias.key required.declaration.family
      | Export_module (key, target) ->
          if find "required module" key actual.modules <> find "module" key expected.modules then
            Desugar.fail "module %s is not an alias of %s" key target
      | _ -> ()) specs
  | Named _ | Arrow _ -> ()

let rec validate context view =
  let rec declarations view =
    List.map (fun (_, entry) -> entry.declaration) view.types @
    List.concat_map (fun (_, child) -> declarations child) view.modules in
  let context = Indices.extend context (declarations view) in
  let rec visit view =
    List.iter (fun (_, entry) -> Option.iter (fun body ->
      let decl = entry.declaration in
      let env = List.fold_left (fun env (name, sort) ->
        Indices.bind env name Erased sort (Variable name)) { context with params = decl.params } decl.indices in
      ignore (Indices.annotation env body)) entry.expansion) view.types;
    List.iter (fun (_, value) ->
      ignore (Indices.annotation { context with params = value.parameters } value.ty)) view.values;
    List.iter (fun (_, child) -> visit child) view.modules;
    List.iter (fun (_, spec) -> validate context spec) view.signatures;
    Option.iter (fun (input, _, output) ->
      validate context input;
      validate (Indices.extend context (declarations input)) output) view.application in
  visit view

let rec matching expected actual =
  let types = Hashtbl.create 8 and values = Hashtbl.create 8 in
  let lookup table key = Option.value (Hashtbl.find_opt table key) ~default:key in
  let rec collect spec impl =
    List.iter (fun (key, value) ->
      Option.iter (fun item -> Hashtbl.replace values value.symbol item.symbol)
        (List.assoc_opt key impl.values)) spec.values;
    List.iter (fun (key, entry) ->
      let item = find "required type" key impl.types in
      if List.length item.declaration.params <> List.length entry.declaration.params then
        Desugar.fail "type arity mismatch for %s" key;
      Hashtbl.replace types entry.declaration.family item.declaration.family) spec.types;
    List.iter (fun (key, child) -> collect child (find "required module" key impl.modules)) spec.modules
  in
  let rec check spec impl =
    List.iter (fun (key, entry) ->
      let span = Source.declaration entry.symbol in
      let item = Source.protect ?span ~definition:key (fun () -> find "required value" key impl.values) in
      if List.length entry.parameters <> List.length item.parameters ||
         normalize entry.parameters (map_ty ~symbol:(lookup values) (lookup types) entry.ty) <> normalize item.parameters item.ty then begin
        if Source.active () then
          let labels = List.map (fun location -> location, "implemented here")
            (Option.to_list (Source.declaration item.symbol)) in
          Information.fail ~code:"E0302" ?span ~definition:key ~labels
            (Printf.sprintf "signature mismatch for %s: expected `%s`, found `%s`" key
              (Core.show_type entry.ty) (Core.show_type item.ty))
        else Desugar.fail "signature mismatch for %s" key
      end) spec.values;
    List.iter (fun (key, entry) ->
      let item = find "required type" key impl.types in
      let expansion entry =
        let decl = entry.declaration in
        let env = List.mapi (fun index (name, _) -> name, Variable (string_of_int index)) decl.indices in
        Option.map (Substitution.normalize decl.params env) entry.expansion in
      if Option.map (map_ty ~symbol:(lookup values) (lookup types)) (expansion entry) <> expansion item then
        Desugar.fail "type alias mismatch for %s" key;
      let rows (decl : data_decl) = List.map (fun (tag, signature) ->
        tag, normalize decl.params signature) decl.constructors in
      let sorts (decl : data_decl) = List.map (fun (_, ty) -> normalize decl.params ty) decl.indices in
      if sorts (map_decl (lookup types) entry.declaration) <> sorts item.declaration then
        Desugar.fail "index mismatch for %s" key;
      if not entry.abstract && (item.abstract ||
          entry.declaration.labels <> item.declaration.labels ||
          rows (map_decl (lookup types) entry.declaration) <> rows item.declaration) then
        Desugar.fail "constructor mismatch for %s" key) spec.types;
    List.iter (fun (key, child) -> check child (find "required module" key impl.modules)) spec.modules;
    match spec.application, impl.application with
    | None, None -> ()
    | Some (input, _, result), Some (arg, _, output) ->
      ignore (matching arg input);
        collect input arg; check input arg; collect result output; check result output
    | _ -> Desugar.fail "expected a different module kind"
  in
  collect expected actual;
  check expected actual;
  lookup values, lookup types

let seal expected actual =
  let symbols, families = matching expected actual in
  let rec restrict expected actual =
    let modules = List.map (fun (key, child) ->
      key, restrict child (find "required module" key actual.modules)) expected.modules in
    let application = match expected.application, actual.application with
      | Some (_, _, result), Some (arg, prefix, output) -> Some (arg, prefix, restrict result output)
      | _ -> None in
    { expected with modules; application }
  in
  restrict (rename symbols families expected) actual