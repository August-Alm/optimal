let library ~name imports (source : Ast.library) =
  if name = "" || List.mem_assoc name imports.Imports.requires then Desugar.fail "invalid library name %s" name;
  let declarations = imports.declarations @ source.declarations in
  let decls, groups, _ = Desugar.resolve imports.names declarations source.definitions in
  let names = List.map (fun (group : Ast.group) ->
    List.map (fun (member : Ast.definition) -> member.name) group.members) source.definitions in
  Desugar.distinct "export" (List.concat names @ List.concat_map fst imports.names);
  let families = Array.of_list (Imports.family_names declarations) in
  let mapping = Array.init (Array.length families) Fun.id in
  let context = Array.of_list decls in
  let add older (names, (group : Terms.group)) =
    let rec linked state index params = function
      | [] -> Imports.linked imports state index params
      | (entry : Artifact.group) :: _ when index = 0 -> Scheme.instantiate mapping entry.scheme state params
      | _ :: rest -> linked state (index - 1) params rest
    in
    let group, scheme = Analyze.group decls (fun state index params -> linked state index params older) group in
    let rec reference index member = function
      | [] -> Imports.name imports index member
      | (entry : Artifact.group) :: _ when index = 0 -> (List.nth entry.members member).name
      | _ :: rest -> reference (index - 1) member rest
    in
    let target group member = Template.Export (match group with
      | None -> List.nth names member
      | Some index -> reference index member older) in
    let build name (definition : Terms.definition) =
      let implementation = Lower.template context target definition.body in
      Artifact.{ name; signature = definition.signature; implementation }
    in
    Artifact.{ scheme; members = List.map2 build names group.members } :: older
  in
  let groups = List.fold_left add [] (List.combine names (List.rev groups)) in
  Artifact.{ name; requires = imports.requires; declarations = source.declarations; families; groups }