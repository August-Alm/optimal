open Core

let rec index ?(symbol = Fun.id) lookup = function
  | Variable name -> lookup name
  | Constructor (tag, fields) -> Constructor (tag, List.map (index ~symbol lookup) fields)
  | Call (name, args) -> Call (symbol name, List.map (index ~symbol lookup) args)

let variable env name =
  match List.assoc_opt name env with Some value -> value | None -> Variable name

let rec apply ?(params = []) ?(rename = Fun.id) ?(symbol = Fun.id) ?(builtin = fun _ -> None) ?(binder = Fun.id) ?expand env annotation =
  let visit = apply ~params ~rename ~symbol ~builtin ~binder ?expand env in
  let family name args indices =
    let args = List.map visit args in
    match expand with
    | Some resolve -> resolve name args indices
    | None ->
        let name = rename name in
        match indices with
        | _ :: _ -> Indexed (name, args, indices)
        | [] -> match builtin name, args with
          | Some ty, [] -> ty
          | _ -> Data (name, args) in
  match annotation with
  | Int | Float | Bool | Unit | String -> annotation
  | Param name -> Option.value (List.assoc_opt name params) ~default:annotation
  | Arr (dom, cod) -> Arr (visit dom, visit cod)
  | Product fields -> Product (List.map visit fields)
  | Pi (mode, name, dom, cod) ->
      let key = binder name in
      Pi (mode, key, visit dom, apply ~params ~rename ~symbol ~builtin ~binder ?expand ((name, Variable key) :: env) cod)
  | Data (name, args) -> family name args []
  | Indexed (name, args, indices) -> family name args (List.map (index ~symbol (variable env)) indices)

let normalize params env annotation =
  let params = List.mapi (fun number name -> name, Param (string_of_int number)) params in
  let counter = ref 0 in
  let binder _ = incr counter; "#pi" ^ string_of_int !counter in
  apply ~params ~binder env annotation