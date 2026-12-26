open Ast
open Interface

let family scope name =
  let owner, key = owner scope name in
  find "type" key owner.types

let ty scope = map_ty (fun name ->
  if (name = "int" || name = "bool") && not (List.mem_assoc name scope.types) then name
  else (family scope name).declaration.family)

let declaration scope decl =
  { decl with constructors = List.map (fun (tag, fields) -> tag, List.map (ty scope) fields) decl.constructors }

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
    (not pattern || List.map (fun (_, tag) -> snd (owner scope tag)) tags =
      List.map fst entry.declaration.constructors) &&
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
  let annotation = ty scope in
  let rec visit locals expr =
    let emit = visit locals in
    match expr with
    | Literal _ -> expr
    | Name (name, args) ->
        let symbol = if List.mem name locals then name else
          let context, short = owner scope name in (find "value" short context.values).symbol in
        Name (symbol, List.map annotation args)
    | App (fn, arg) -> App (emit fn, emit arg)
    | Binary (op, left, right) -> Binary (op, emit left, emit right)
    | If (cond, yes, no) -> If (emit cond, emit yes, emit no)
    | Lam (name, dom, body) -> Lam (name, annotation dom, visit (name :: locals) body)
    | Bind (name, ann, value, body) -> Bind (name, annotation ann, emit value, visit (name :: locals) body)
    | Con ((qualifier, tag) as key, args, fields) ->
        let family = constructor ~pattern:false scope qualifier [key] in
        Con ((Some family, snd (owner scope tag)), List.map annotation args, List.map emit fields)
    | Match (explicit, scrutinee, result, arms) ->
        let family = constructor ~pattern:true scope explicit (List.map (fun (tag, _, _) -> tag) arms) in
        let arm ((_, tag), names, body) =
          (Some family, snd (owner scope tag)), names, visit (names @ locals) body in
        Match (Some family, emit scrutinee, annotation result, List.map arm arms)
  in
  visit []