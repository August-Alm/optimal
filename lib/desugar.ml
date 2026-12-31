open Lang.Ast

type program = Program.t = {
  decls : Types.data_decl list;
  library : Terms.group list;
  main : Terms.expr;
  result : Types.ty;
}

exception Error = Source.Resolution

let fail format =
  Printf.ksprintf (fun message -> raise (Error message)) format

let distinct kind names =
  let seen = Hashtbl.create 8 in
  List.iter (fun name ->
    if Hashtbl.mem seen name then fail "duplicate %s %s" kind name;
    Hashtbl.add seen name ()) names

let index names name = List.find_index (String.equal name) names

let arity name expected args =
  if List.length args <> expected then
    fail "%s expects %d arguments, got %d" name expected (List.length args)

let resolve imports declarations groups =
  let families = List.mapi (fun number decl -> number, decl) declarations in
  distinct "family" (List.map (fun decl -> decl.family) declarations);
  let family name =
    match List.find_opt (fun (_, decl) -> decl.family = name) families with
    | Some entry -> entry
    | None -> fail "unknown family %s" name
  in
  let rec ty params = function
    | Pi (Relevant, _, dom, cod) -> Types.Arr (ty params dom, ty params cod)
    | Pi (Erased, _, _, cod) -> ty params cod
    | Indexed (family, args, _) -> ty params (Data (family, args))
    | Product fields -> ty params (Data (Tuples.family (List.length fields), fields))
    | Int -> Types.Int
    | Float -> Types.Float
    | Bool -> Types.Bool
    | Unit -> Types.Unit
    | String -> Types.String
    | Data (name, []) when not (List.exists (fun (_, decl) -> decl.family = name) families) ->
        (match primitive name with Some scalar -> ty params scalar | None -> fail "unknown family %s" name)
    | Param name ->
        (match index params name with
        | Some position -> Types.Param position
        | None -> fail "unbound parameter %s" name)
    | Arr (dom, cod) -> Types.Arr (ty params dom, ty params cod)
    | Data (name, args) ->
        let number, decl = family name in
        arity name (List.length decl.params) args;
        Types.Data (number, List.map (ty params) args)
  in
  let declaration decl =
    distinct "constructor" (List.map fst decl.constructors);
    distinct "parameter" decl.params;
    let constructors = List.map (fun (_, signature) ->
      let _, fields, _ = constructor_parts signature in
      List.map (ty decl.params) fields
    ) decl.constructors in
    Types.{ arity = List.length decl.params; constructors }
  in
  let decls = List.map declaration declarations in
  let choose qualifier description matches =
    let candidates =
      match qualifier with None -> families | Some name -> [family name]
    in
    match List.filter (fun (_, decl) -> matches decl) candidates with
    | [entry] -> entry
    | [] -> fail "no family matches %s" description
    | _ -> fail "ambiguous %s: specify the family" description
  in
  let expression ?owner params recursive imports =
    let origin spelling = Option.map (fun location -> { Types.spelling; location; owner })
        (Source.identifier_span spelling) in
    let annotation = ty params in
    let rec reference name args offset = function
      | [] -> fail "unbound name %s" name
      | (members, count) :: older ->
          match index members name with
          | None -> reference name args (offset + 1) older
          | Some member ->
              arity name count args;
              Terms.Ref (offset, member, List.map annotation args)
    in
    let rec expr locals = function
      | Impossible -> Terms.Impossible
      | Record _ | Project _ -> fail "unelaborated record expression"
      | Do _ | Lambda _ -> fail "unelaborated expression"
      | Inst (value, _) | Ghost (_, _, value) -> expr locals value
      | Literal literal ->
          (match literal with Int value -> Primitive.check value | Float _ | Bool _ | Unit | String _ -> ());
          Terms.Literal literal
      | Binary (op, left, right) ->
          Terms.Binary (op, expr locals left, expr locals right)
      | If (condition, yes, no) ->
          Terms.If (expr locals condition, expr locals yes, expr locals no)
      | Name (name, args) ->
          (match index locals name with
          | Some position -> arity name 0 args; Terms.Var (position, origin name)
          | None ->
              match index recursive name with
              | Some member -> arity name 0 args; Terms.Recur member
              | None -> reference name args 0 imports)
      | Lam (name, dom, body) -> Terms.Lam (origin name, annotation dom, expr (name :: locals) body)
      | App (fn, arg) -> Terms.App (expr locals fn, expr locals arg)
      | Bind (name, ann, value, body) ->
          Terms.Bind (origin name, annotation ann, expr locals value, expr (name :: locals) body)
        | Tuple (Product types, fields) ->
          let number, _ = family (Tuples.family (List.length fields)) in
          Terms.Con (number, List.map annotation types, 0, List.map (expr locals) fields)
        | Tuple _ -> fail "invalid checked tuple"
        | Unpack (names, value, result, body) ->
          let number, _ = family (Tuples.family (List.length names)) in
          Terms.CasesOnData (expr locals value, annotation result,
          [expr (List.rev_append names locals) body], number)
        | Con ((qualifier, tag), args, _, fields) ->
          let number, decl =
            choose qualifier tag (fun decl -> List.mem_assoc tag decl.constructors) in
          arity decl.family (List.length decl.params) args;
          let position = Option.get (index (List.map fst decl.constructors) tag) in
          let _, domains, _ = constructor_parts (List.assoc tag decl.constructors) in
          arity tag (List.length domains) fields;
          Terms.Con (number, List.map annotation args, position, List.map (expr locals) fields)
      | Match (qualifier, scrutinee, result, arms) ->
          if arms = [] && qualifier = None then fail "empty match requires a family";
          let matches decl =
            Types.pairwise (fun ((owner, tag), _, _, _) (name, _) ->
              tag = name && (owner = None || owner = Some decl.family)) arms decl.constructors
          in
          let number, decl = choose qualifier "ordered match arms" matches in
          let branch ((_, tag), _, names, body) (_, signature) =
            let _, fields, _ = constructor_parts signature in
            arity tag (List.length fields) names;
            distinct "pattern variable" names;
            expr (List.rev_append names locals) body
          in
          Terms.CasesOnData (expr locals scrutinee, annotation result,
            List.map2 branch arms decl.constructors, number)
    in
    expr []
  in
  let add_group (imports, library) (group : checked_group) =
    let names = List.map (fun member -> member.name) group.members in
    distinct "member" names;
    distinct "parameter" group.params;
    let definition member : Terms.definition =
      let body = expression ~owner:(display_name member.name) group.params names imports in
      { signature = ty group.params member.signature; body = body member.body }
    in
    let count = List.length group.params in
    let resolved : Terms.group =
      { arity = count; members = List.map definition group.members }
    in
    (names, count) :: imports, resolved :: library
  in
  let imports, library = List.fold_left add_group (imports, []) groups in
  decls, library, ty, (fun main result ->
    { decls; library; main = expression [] [] imports main; result = ty [] result })

let program (source : Lang.Ast.program) =
  let decls, groups = List.fold_right (fun item (decls, groups) -> match item with
    | Declaration decl -> decl :: decls, groups
    | Definition group -> decls, group :: groups
    | _ -> fail "module declarations require module elaboration") source.items ([], []) in
  let decls = decls @ Tuples.layouts ~main:(source.result, source.main) decls [] groups in
  let groups, main = Checking.program decls groups source.main source.result in
  let _, _, _, finish = resolve [] decls groups in
  finish main source.result