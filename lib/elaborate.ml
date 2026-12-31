open Ast
open Interface

let run ?(on_group = fun _ _ -> ()) libraries prefix items =
  let plan = Plan.create () in
  let imported = List.map (fun (lib : Artifact.t) -> lib.name, lib.interface) libraries in
  let external_decls = List.concat_map (fun (lib : Artifact.t) -> lib.declarations) libraries in
  let rec parameters view =
    List.iter (fun (_, entry) -> Plan.declare plan entry.declaration) view.types;
    List.iter (fun (_, value) -> Plan.add plan (Parameter value)) view.values;
    List.iter (fun (_, child) -> parameters child) view.modules
  in
  let rec structure scope prefix items =
    let rec loop scope public = function
      | [] -> scope, public
      | item :: rest ->
          let extend view =
            let check field = List.iter (fun (key, _) ->
              if List.mem_assoc key (field public) then Desugar.fail "duplicate module component %s" key)
              (field view) in
            check (fun env -> env.types); check (fun env -> env.values);
            check (fun env -> env.modules); check (fun env -> env.signatures);
            loop (overlay view scope) (overlay view public) rest
          in
          match item with
          | Import key ->
              let view = find "library" key imported in
              plan.imports <- key :: plan.imports;
              loop { scope with modules = Signature.bind key view scope.modules } public rest
          | Open name ->
              let view = path scope name in
              if view.application <> None then Desugar.fail "cannot open functor %s" name;
              loop (overlay view scope) public rest
          | Signature (key, spec) ->
              let view = Signature.resolve scope (join prefix ("$sig" ^ key)) spec in
              extend { empty with signatures = [key, view] }
          | Module (key, expr) ->
              let view = evaluate scope (join prefix key) expr in
              extend { empty with modules = [key, view] }
            | Alias alias ->
              extend { empty with types = [alias.key, Names.alias scope prefix alias] }
          | Declaration _ ->
              let rec collect acc = function
                | Declaration decl :: tail -> collect (decl :: acc) tail
                | tail -> List.rev acc, tail in
              let decls, remaining = collect [] (item :: rest) in
              let types = List.map (fun decl -> decl.family,
                { abstract = false; expansion = None; declaration = { decl with family = join prefix decl.family } }) decls in
              let env = overlay { empty with types } scope in
              let types = map_entries (fun entry ->
                let declaration = Names.declaration env entry.declaration in
                Plan.declare plan declaration;
                { entry with declaration }) types in
              List.iter (fun (key, _) -> if List.mem_assoc key public.types then
                Desugar.fail "duplicate type %s" key) types;
              let view = { empty with types } in
              loop (overlay view scope) (overlay view public) remaining
            | World (name, signature, operator) ->
              if prefix <> "Io" then Desugar.fail "%s is private to Io" operator;
              let value = { symbol = join prefix name; parameters = []; ty = Names.ty scope signature } in
              Plan.add plan (World (value, operator));
              extend { empty with values = [name, value] }
            | Definition group ->
              let values = List.map (fun member ->
                let symbol = join prefix member.name in
                Source.qualify member.name symbol;
                let ty = Source.definition symbol (fun () -> Names.ty scope member.signature) in
                member.name, { symbol; parameters = group.params; ty }) group.members in
              let view = { empty with values } in
              let env = overlay view scope in
              on_group env group;
              let members = List.map2 (fun member (_, value) ->
                let body = Source.definition value.symbol (fun () -> Names.expression env member.body) in
                { name = value.symbol; signature = value.ty; body })
                group.members values in
              Plan.add plan (Define { group with members });
              extend view
    in
    loop scope empty items
  and evaluate scope prefix = function
    | Path name -> path scope name
    | Structure items -> snd (structure scope prefix items)
    | Seal (expr, spec) ->
        let actual = evaluate scope prefix expr in
        let expected = Signature.resolve scope (join prefix "$spec") spec in
        Signature.seal expected actual
    | Functor (key, spec, expr) ->
        let signature = Signature.resolve scope (join prefix "$spec") spec in
        if signature.application <> None then Desugar.fail "functor parameters must be structures";
        let arg = Signature.freshen (join prefix "$arg") signature in
        parameters arg;
        let body = join prefix "$body" in
        let result = evaluate { scope with modules = (key, arg) :: scope.modules } body expr in
        { empty with application = Some (arg, body, result) }
    | Apply (fn, name) ->
        let view = evaluate scope (join prefix "$partial") fn in
        let arg, body, result = match view.application with
          | Some parts -> parts | None -> Desugar.fail "application of a structure" in
        let values, types = Signature.matching arg (path scope name) in
        let symbols = Plan.substitute body prefix values and families = Plan.substitute body prefix types in
        List.iter (fun decl -> if Plan.inside body decl.family then
          Plan.declare plan (map_decl families decl)) (external_decls @ List.rev plan.declarations);
        Plan.add plan (Instantiate { prefix = body; symbols; families });
        rename symbols families result
  in
  let scope, interface = structure empty prefix items in
  plan, scope, interface