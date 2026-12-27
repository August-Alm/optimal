open Artifact

let group ?(families = Fun.id) mapping symbols entry =
  let rec ty = function
    | Types.Data (family, args) -> Types.Data (mapping.(family), List.map ty args)
    | Arr (dom, cod) -> Arr (ty dom, ty cod)
    | other -> other in
  let node = function
    | Scheme.Layout (family, args, rows) -> Scheme.Layout (mapping.(family), args, rows)
    | other -> other in
  let target = function
    | Template.Export name -> Template.Export (symbols name)
    | Local _ -> Desugar.fail "local reference in library template" in
  let member (item : member) =
    let implementation = item.implementation in
    let dependencies = Array.map target implementation.dependencies in
    let params, annotation = item.dependent in
    { name = symbols item.name; signature = ty item.signature;
      dependent = params, Interface.map_ty families annotation;
      implementation = { implementation with dependencies } } in
  let scheme = entry.scheme in
  let obligations = List.map (fun (key, args, result) -> symbols key, args, result) scheme.obligations in
  { scheme = { scheme with nodes = Array.map node scheme.nodes; obligations };
    members = List.map member entry.members }

let mapping families rename = Array.map (fun key ->
  let name = rename key in
  match Desugar.index families name with
  | Some index -> index
  | None -> Desugar.fail "unresolved type %s" name)

let specialize decls mapping resolve_symbol entry =
  let open Types in
  let state = Infer.create decls in
  let params = List.init entry.scheme.arity (fun index -> Infer.fresh state (Infer.Rigid index)) in
  let require state key args result = match resolve_symbol key with
    | None -> Scheme.defer state key args result
    | Some (scheme, index) ->
        let actual = List.nth (Scheme.instantiate mapping scheme state args) index in
        Infer.unify state result actual in
  let exports = Scheme.instantiate ~require mapping entry.scheme state params in
  let scheme = Scheme.capture state params exports in
  Infer.complete state;
  ignore (Ranks.solve state.ranks);
  { entry with scheme }