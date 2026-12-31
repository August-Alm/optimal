open Artifact

type destination = Family of int | Scalar of Types.ty * Scheme.node

let group ?(families = Fun.id) mapping symbols entry =
  let rec ty = function
    | Types.Data (family, args) ->
        (match mapping.(family) with
         | Family index -> Types.Data (index, List.map ty args)
         | Scalar (scalar, _) -> scalar)
    | Arr (dom, cod) -> Arr (ty dom, ty cod)
    | other -> other in
  let node = function
    | Scheme.Layout (family, args, rows) ->
      (match mapping.(family) with
       | Family index -> Scheme.Layout (index, args, rows)
       | Scalar (_, node) -> node)
    | other -> other in
  let target = function
    | Template.Export name -> Template.Export (symbols name)
    | Local _ -> Desugar.fail "local reference in library template" in
  let member (item : member) =
    let annotation = Interface.map_ty ~symbol:symbols families in
    let rec relocate = function
      | Core.Local _ as value -> value
      | Build (tag, fields) -> Core.Build (tag, List.map relocate fields)
      | Invoke (name, args) -> Core.Invoke (symbols name, List.map relocate args)
      | Let (key, value, body) -> Core.Let (key, relocate value, relocate body)
      | Cases (value, arms) -> Core.Cases (relocate value, List.map (fun (tag, (names, body)) ->
          tag, (names, relocate body)) arms) in
    let reduction = Option.map (fun (fn : Core.total_function) ->
      { Core.inputs = Interface.map_entries annotation fn.inputs; output = annotation fn.output;
        equation = relocate fn.equation }) item.reduction in
    let implementation = item.implementation in
    let dependencies = Array.map target implementation.dependencies in
    let params, dependent = item.dependent in
    { item with name = symbols item.name; signature = ty item.signature; reduction;
      dependent = params, annotation dependent;
      implementation = { implementation with dependencies } } in
  let scheme = entry.scheme in
  let obligations = List.map (fun (key, args, result) -> symbols key, args, result) scheme.obligations in
  { scheme = { scheme with nodes = Array.map node scheme.nodes; obligations };
    members = List.map member entry.members }

let mapping families rename = Array.map (fun key ->
  let name = rename key in
  match Core.primitive name with
  | Some Int -> Scalar (Types.Int, Scheme.IntType)
  | Some Float -> Scalar (Types.Float, Scheme.FloatType)
  | Some Bool -> Scalar (Types.Bool, Scheme.BoolType)
  | Some Unit -> Scalar (Types.Unit, Scheme.UnitType)
  | Some String -> Scalar (Types.String, Scheme.StringType)
  | _ ->
      match Desugar.index families name with
      | Some index -> Family index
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