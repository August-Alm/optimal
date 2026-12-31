open Artifact

let build ?main name available items =
  let plan, scope, interface = Elaborate.run available.Imports.libraries name items in
  let imports = Imports.select available plan.imports in
  let declarations = List.rev plan.declarations in
  let parameters = List.filter_map (function
    | Plan.Parameter value | World (value, _) -> Some value.ty | _ -> None) plan.steps in
  let definitions = List.filter_map (function Plan.Define group -> Some group | _ -> None) plan.steps in
  let main = Option.map (fun (result, body) -> Source.definition "main" (fun () ->
    Names.ty scope result, Names.expression scope body)) main in
  let declarations = declarations @ Tuples.layouts ?main declarations parameters definitions in
  let all = Tuples.merge (imports.declarations @ declarations) in
  let core = Indices.create all and globals = ref [] in
  let families = Imports.family_names all in
  let tuples = Array.of_list (List.map (String.starts_with ~prefix:"$tuple") families) in
  let rec tuple_only = function
    | Terms.Con (family, _, _, fields) -> tuples.(family) && List.for_all tuple_only fields
    | CasesOnData (value, _, arms, family) ->
        tuples.(family) && tuple_only value && List.for_all tuple_only arms
    | Lam (_, _, body) -> tuple_only body
    | Binary (_, left, right) | App (left, right) | Bind (_, _, left, right) ->
        tuple_only left && tuple_only right
    | If (test, yes, no) -> tuple_only test && tuple_only yes && tuple_only no
    | Impossible | Literal _ | Var _ | Ref _ | Recur _ -> true in
  let identity = Array.init (List.length families) Fun.id in
  let decls, _, ty, _ = Desugar.resolve [] all [] in
  let context = Array.of_list decls in
  let groups = ref [] and entries = ref [] in
  let symbols = Hashtbl.create 32 in
  let register entry =
    let names = List.mapi (fun index (member : member) ->
      Option.iter (Hashtbl.replace core.totals member.name) member.reduction;
      globals := (member.name, member.dependent) :: !globals;
      Hashtbl.add symbols member.name (entry.scheme, index);
      member.name) entry.members in
    entries := ((names, entry.scheme.arity), Scheme.instantiate identity entry.scheme) :: !entries;
    groups := entry :: !groups
  in
  List.iter (fun (lib : Artifact.t) ->
    let mapping = Relocate.mapping families Fun.id lib.families in
    List.iter (fun entry -> register (Relocate.group mapping Fun.id entry)) (List.rev lib.groups)) imports.libraries;
  let imported = !groups in
  let step = function
    | Plan.World (value, operator) ->
        let expected, implementation = Lower.world_operator operator in
        if value.ty <> expected then Desugar.fail "invalid signature for %s" operator;
        let signature = ty [] expected in
        let state = Types.Infer.create decls in
        let result = Types.Infer.instantiate state [] signature in
        let scheme = Scheme.capture state [] [result] in
        register { scheme; members = [{ name = value.symbol; dependent = [], expected; reduction = None;
                                        signature; tuple_only = false; implementation }] }
    | Plan.Parameter value ->
        ignore (Indices.annotation { core with params = value.parameters } value.ty);
        globals := (value.symbol, (value.parameters, value.ty)) :: !globals;
        let signature = ty value.parameters value.ty in
        let instantiate state args =
          let result = Types.Infer.instantiate state args signature in
          Scheme.defer state value.symbol args result;
          [result] in
        entries := (([value.symbol], List.length value.parameters), instantiate) :: !entries
    | Instantiate { prefix; symbols = rename; families = relocate } ->
        let mapping = Relocate.mapping families relocate (Array.of_list families) in
        List.iter (fun entry ->
          let first : member = List.hd entry.members in
          if Plan.inside prefix first.name then
            Relocate.group ~families:relocate mapping rename entry
            |> Relocate.specialize decls identity (Hashtbl.find_opt symbols)
            |> register) (List.rev !groups)
    | Define source ->
        let source = Checking.group core !globals source in
        let parameters = source.params in
        let names, schemes = List.split !entries in
        let group, scheme = Source.group source (fun () ->
          let _, resolved, _, _ = Desugar.resolve names all [source] in
          let linked state index args = (List.nth schemes index) state args in
          Analyze.group decls linked (List.hd resolved)) in
        let target owner index = Template.Export (match owner with
          | None -> (List.nth source.members index).name
          | Some offset -> List.nth (fst (List.nth names offset)) index) in
        let member (source : Core.ty Core.member) (definition : Terms.definition) =
          { name = source.name; dependent = parameters, source.signature; signature = definition.signature;
            reduction = Hashtbl.find_opt core.totals source.name;
            tuple_only = tuple_only definition.body;
            implementation = Lower.template context target definition.body } in
          register { scheme; members = List.map2 member source.members group.members }
  in
  List.iter step (List.rev plan.steps);
  Signature.validate core interface;
  let groups = List.take (List.length !groups - List.length imported) !groups in
  let library = { name; interface; signature_text = ""; requires = imports.requires; declarations;
                  families = Array.of_list families; groups } in
  library, scope, imports, core, !globals, main

let library ?signature_file ~name ~signature:Lang.{ spec = signature; text = signature_text } imports source =
  let name = String.capitalize_ascii name in
  if name = "" || name.[0] < 'A' || name.[0] > 'Z' || List.mem_assoc name imports.Imports.requires ||
      not (String.for_all (function 'A'..'Z' | 'a'..'z' | '0'..'9' | '_' -> true | _ -> false) name)
  then Desugar.fail "invalid library name %s" name;
  let library, scope, dependencies, core, _, _ = build name imports source in
  let imported = List.filter_map (function
    | Ast.Import key ->
        let lib = List.find (fun (lib : Artifact.t) -> lib.name = key) dependencies.libraries in
        Some (key, lib.interface)
    | _ -> None) source in
  let scope = { scope with signatures = library.interface.signatures } in
  let interface =
    try
      let expected = Signature.resolve ~imported scope (Interface.join name "$spec") signature in
      Signature.check_aliases scope expected library.interface signature;
      let sealed = Signature.seal expected library.interface in
      Signature.validate core sealed;
      sealed
    with Desugar.Error message | Types.Error message ->
      let location = Option.value signature_file ~default:("signature of " ^ name) in
      Desugar.fail "%s: %s" location message in
  { library with interface; signature_text }