open Terms

type binding = Bound of int | Inline of (int -> expr)

let expression decls expression =
  let rec visit counts = function
    | (Impossible | Literal _ | Ref _ | Recur _) as leaf -> fun _ _ -> leaf
    | Var (index, origin) ->
        let uses = Types.lookup "unbound variable" counts index in
        incr uses;
        fun depth env ->
          (match List.nth env index with
           | Bound level -> Var (depth - level - 1, origin)
           | Inline emit -> emit depth)
    | Bind (origin, ann, value, body) ->
        let uses = ref 0 in
        let body = visit (uses :: counts) body in
        if !uses = 0 then
          fun depth env -> body depth (Inline (fun _ -> assert false) :: env)
        else
          let value = visit counts value in
          if !uses = 1 then
            fun depth env -> body depth (Inline (fun inner -> value inner env) :: env)
          else
            fun depth env ->
              Bind (origin, ann, value depth env, body (depth + 1) (Bound depth :: env))
    | Lam (origin, ann, body) ->
        let body = visit (ref 0 :: counts) body in
        fun depth env -> Lam (origin, ann, body (depth + 1) (Bound depth :: env))
    | App (fn, arg) ->
        let fn = visit counts fn and arg = visit counts arg in
        fun depth env -> App (fn depth env, arg depth env)
    | Binary (op, left, right) ->
        let left = visit counts left and right = visit counts right in
        fun depth env -> Binary (op, left depth env, right depth env)
    | If (condition, yes, no) ->
        let condition = visit counts condition in
        let yes = visit counts yes and no = visit counts no in
        fun depth env -> If (condition depth env, yes depth env, no depth env)
    | Con (family, args, tag, fields) ->
        let fields = List.map (visit counts) fields in
        fun depth env ->
          Con (family, args, tag, List.map (fun field -> field depth env) fields)
    | CasesOnData (scrutinee, result, branches, family) ->
        let scrutinee = visit counts scrutinee in
        let rows = (Types.lookup "unknown family" decls family).Types.constructors in
        let arm fields branch =
          let branch =
            visit (List.fold_left (fun acc _ -> ref 0 :: acc) counts fields) branch
          in
          fun depth env ->
            let depth, env = List.fold_left (fun (level, acc) _ ->
              level + 1, Bound level :: acc) (depth, env) fields in
            branch depth env
        in
        let branches = List.map2 arm rows branches in
        fun depth env -> CasesOnData (scrutinee depth env, result,
          List.map (fun branch -> branch depth env) branches, family)
  in
  visit [] expression 0 []

let group decls group =
  let rewrite = expression decls in
  let member definition = { definition with body = rewrite definition.body } in
  { group with members = List.map member group.members }

let program ?(linked = no_imports) (source : Program.t) =
  ignore (check_program ~linked source.decls source.library source.main source.result);
  { source with main = expression source.decls source.main;
                library = List.map (group source.decls) source.library }