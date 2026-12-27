open Core

type t = Name of string | Wildcard | Tuple of t list

let variable = function "_" -> Wildcard | name -> Name name

let rec names = function
  | Name name -> [name]
  | Wildcard -> []
  | Tuple fields -> List.concat_map names fields

let rec bind key = function
  | Name name -> name, Fun.id
  | Wildcard -> key, Fun.id
  | Tuple fields ->
      let variables, wrap = bind_fields key fields in
      key, (fun body -> Unpack (variables, Name (key, []), None, wrap body))
and bind_fields prefix fields =
  let bindings = List.mapi (fun index field -> bind (prefix ^ "." ^ string_of_int index) field) fields in
  List.map fst bindings, (fun body -> List.fold_right (fun (_, wrap) rest -> wrap rest) bindings body)

let single pattern =
  Indices.distinct (names pattern);
  bind "$pattern" pattern

let arm tag indices fields body =
  let indices = List.mapi (fun index name ->
    if name = "_" then "$index" ^ string_of_int index else name) indices in
  Indices.distinct (indices @ List.concat_map names fields);
  let variables, wrap = bind_fields "$field" fields in
  tag, indices, variables, wrap body

let cases family value result = function
  | [`Wildcard body] when family = None ->
      let body = match result with
        | None -> body
        | Some _ -> Bind ("$result", result, body, Name ("$result", [])) in
      Bind ("$ignored", None, value, body)
  | [`Tuple (fields, body)] when family = None ->
      Indices.distinct (List.concat_map names fields);
      let variables, wrap = bind_fields "$tuple" fields in
      Unpack (variables, value, result, wrap body)
  | arms -> Match (family, value, result, List.map (function
      | `Constructor arm -> arm
      | `Wildcard body -> (None, "_"), [], [], body
      | `Tuple _ -> raise (Types.Error "tuple match requires a single unqualified arm")) arms)