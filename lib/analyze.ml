open Types

let group decls linked (source : Terms.group) =
  let check group =
    let state = Infer.create decls in
    let params = List.init source.arity (fun index -> Infer.fresh state (Infer.Rigid index)) in
    let exports = Terms.instance ~linked state [] group params in
    state, params, exports
  in
  ignore (check source);
  let group = Let_elimination.group decls source in
  let state, params, exports = check group in
  let scheme = Scheme.capture state params exports in
  Infer.complete state;
  ignore (Ranks.solve state.ranks);
  group, scheme