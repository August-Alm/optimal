open Core

let rec index lookup = function
  | Variable name -> lookup name
  | Constructor (tag, fields) -> Constructor (tag, List.map (index lookup) fields)

let variable env name =
  match List.assoc_opt name env with Some value -> value | None -> Variable name

let rec apply ?(params = []) ?(rename = Fun.id) ?(builtin = fun _ -> None) ?(binder = Fun.id) env annotation =
  let visit = apply ~params ~rename ~builtin ~binder env in
  match annotation with
  | Int | Float | Bool | Unit | String -> annotation
  | Param name -> Option.value (List.assoc_opt name params) ~default:annotation
  | Arr (dom, cod) -> Arr (visit dom, visit cod)
  | Product fields -> Product (List.map visit fields)
  | Pi (mode, name, dom, cod) ->
      let key = binder name in
        Pi (mode, key, visit dom, apply ~params ~rename ~builtin ~binder ((name, Variable key) :: env) cod)
      | Data (family, args) ->
        let name = rename family in
        (match builtin name, args with
         | Some ty, [] -> ty
         | _ -> Data (name, List.map visit args))
  | Indexed (family, args, indices) ->
      Indexed (rename family, List.map visit args, List.map (index (variable env)) indices)

let normalize params env annotation =
  let params = List.mapi (fun number name -> name, Param (string_of_int number)) params in
  let counter = ref 0 in
  let binder _ = incr counter; "#pi" ^ string_of_int !counter in
  apply ~params ~binder env annotation