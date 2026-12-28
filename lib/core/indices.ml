open Core

let fail format =
  Printf.ksprintf (fun message -> raise (Types.Error message)) format

let find kind key entries = match List.assoc_opt key entries with
  | Some value -> value
  | None -> fail "unknown %s %s" kind key

let zip kind names values =
  if List.length names <> List.length values then
    fail "%s expects %d arguments, got %d" kind (List.length names) (List.length values);
  List.combine names values

let distinct names =
  if List.length names <> List.length (List.sort_uniq compare names) then
    fail "duplicate binder"

type context = {
  totals : (string, total_function) Hashtbl.t;
  families : (string * data_decl) list;
  params : string list;
  locals : (string * (relevance * ty * index)) list;
  equations : (string * index) list ref;
  solutions : (string * ty) list ref;
  serial : int ref;
}

let fresh env prefix = incr env.serial; prefix ^ string_of_int !(env.serial)
let bind env name mode ty value =
  { env with locals = (name, (mode, ty, value)) :: env.locals }
let fork env = { env with equations = ref !(env.equations) }
let flexible name = String.starts_with ~prefix:"?" name

let total env name = match Hashtbl.find_opt env.totals name with
  | Some fn -> fn
  | None -> fail "index function %s must be declared @total" (display_name name)

exception Stuck

let rec reduce env name args =
  let fn = total env name in
  let rec eval locals = function
    | Local key -> List.assoc key locals
    | Build (tag, fields) -> Constructor (tag, List.map (eval locals) fields)
    | Invoke (callee, fields) -> reduce env callee (List.map (eval locals) fields)
    | Let (key, value, body) -> eval ((key, eval locals value) :: locals) body
    | Cases (value, arms) ->
        match eval locals value with
        | Constructor (tag, fields) ->
            let names, body = find "total alternative" tag arms in
            eval (zip tag names fields @ locals) body
        | Variable _ | Call _ -> raise Stuck in
  try eval (zip name (List.map fst fn.inputs) args) fn.equation
  with Stuck -> Call (name, args)

let rec normal env = function
  | Variable name as term -> (match List.assoc_opt name !(env.equations) with
      | None -> term | Some value -> normal env value)
  | Constructor (tag, fields) -> Constructor (tag, List.map (normal env) fields)
  | Call (name, args) -> reduce env name (List.map (normal env) args)

let rec occurs name = function
  | Variable other -> name = other
  | Constructor (_, fields) | Call (_, fields) -> List.exists (occurs name) fields

exception Clash

let rec mentions name = function
  | Int | Float | Bool | Unit | String | Param _ -> false
  | Arr (dom, cod) -> mentions name dom || mentions name cod
  | Pi (_, key, dom, cod) -> mentions name dom || (key <> name && mentions name cod)
  | Product args | Data (_, args) -> List.exists (mentions name) args
  | Indexed (_, args, indices) ->
    List.exists (mentions name) args || List.exists (occurs name) indices

let rec unify ~refine env left right =
  let assign name value =
    if occurs name value then fail "cyclic index refinement";
    env.equations := (name, value) :: !(env.equations) in
  match normal env left, normal env right with
  | left, right when left = right -> ()
  | Variable name, value when flexible name -> assign name value
  | value, Variable name when flexible name -> assign name value
  | Variable name, value | value, Variable name when refine -> assign name value
  | Constructor (tag, fields), Constructor (other, args) when tag = other ->
      List.iter2 (unify ~refine env) fields args
    | (Call _, _) | (_, Call _) when refine ->
      fail "cannot refine a stuck index function; match its argument first"
  | _ -> raise Clash

let resolve env ty = match !(env.solutions) with
  | [] -> ty
  | params -> Substitution.apply ~params [] ty

let rec head env = function
  | Param key as ty when flexible key ->
      (match List.assoc_opt key !(env.solutions) with None -> ty | Some value -> head env value)
  | ty -> ty

let solve env key ty =
  let ty = resolve env ty in
  let rec occurs = function
    | Param name -> name = key
    | Arr (domain, body) | Pi (_, _, domain, body) -> occurs domain || occurs body
    | Product args | Data (_, args) | Indexed (_, args, _) -> List.exists occurs args
    | Int | Float | Bool | Unit | String -> false in
  if occurs ty then fail "infinite type in inferred application";
  let replace = Substitution.apply ~params:[key, ty] [] in
  env.solutions := (key, ty) :: List.map (fun (name, value) -> name, replace value) !(env.solutions)

let rec equal env left right =
  let mismatch () =
    if Source.active () then Information.fail ~code:"E0301"
      (Printf.sprintf "expected `%s`, found `%s`" (show_type (resolve env left)) (show_type (resolve env right)))
    else fail "dependent type mismatch" in
  let same = equal env in
  let args xs ys =
    if List.length xs <> List.length ys then mismatch (); List.iter2 same xs ys
  in
  match head env left, head env right with
  | Int, Int | Float, Float | Bool, Bool | Unit, Unit | String, String -> ()
  | Param name, Param other when name = other -> ()
  | Param key, ty when flexible key -> solve env key ty
  | ty, Param key when flexible key -> solve env key ty
  | Product xs, Product ys -> args xs ys
  | Data (name, xs), Data (other, ys) when name = other -> args xs ys
  | Indexed (name, xs, indices), Indexed (other, ys, values) when name = other ->
      args xs ys;
      (try List.iter2 (unify ~refine:false env) indices values
      with Clash -> if Source.active () then mismatch () else fail "index mismatch in %s" name)
  | Arr (dom, cod), Arr (domain, result) -> same dom domain; same cod result
  | Pi (mode, key, dom, cod), Pi (other, name, domain, result) when mode = other ->
      same dom domain;
      let rigid = fresh env "$" in
      let open_body key body = Substitution.apply [key, Variable rigid] body in
      same (open_body key cod) (open_body name result);
      if List.exists (fun (_, value) -> occurs rigid value) !(env.equations) ||
        List.exists (fun (_, ty) -> mentions rigid ty) !(env.solutions) then
        fail "inferred index escapes a product binder"
  | (Pi (Relevant, _, _, _) as product), Arr (domain, result)
  | Arr (domain, result), (Pi (Relevant, _, _, _) as product) ->
      same product (Pi (Relevant, fresh env "$", domain, result))
  | _ -> mismatch ()

let sort env = function
  | Data (name, []) when (find "index family" name env.families).indices = [] -> ()
  | _ -> fail "index sort must be a closed, unindexed data family"

let rec term env expected = function
  | Call (name, values) ->
      let fn = total env name in
      equal env expected fn.output;
      Call (name, List.map (fun ((_, ty), value) -> term env ty value) (zip name fn.inputs values))
  | Variable name ->
      let _, ty, value = find "index" name env.locals in
      equal env expected ty; value
  | Constructor (tag, values) ->
      sort env expected;
      let family =
        match expected with
        | Data (name, _) -> find "family" name env.families
        | _ -> assert false
      in
      let _, fields, _ = constructor_parts (find "index constructor" tag family.constructors) in
      let args = zip tag fields values in
      Constructor (tag, List.map (fun (ty, value) -> term env ty value) args)

let rec annotation env ty =
  let visit = annotation env in
  match ty with
  | Int | Float | Bool | Unit | String -> ty
  | Param name ->
      if not (List.mem name env.params) then fail "unbound parameter %s" name; ty
  | Arr (dom, cod) -> Arr (visit dom, visit cod)
  | Product fields ->
      if List.length fields < 2 then fail "a tuple requires at least two fields";
      Product (List.map visit fields)
  | Pi (mode, name, dom, cod) ->
      let domain = visit dom and key = fresh env "$" in
      if mode = Erased then sort env domain;
      let codomain = annotation (bind env name mode domain (Variable key)) cod in
      Pi (mode, key, domain, codomain)
  | Data (name, []) when not (List.mem_assoc name env.families) ->
      (match primitive name with Some ty -> ty | None -> fail "unknown family %s" name)
  | Data (name, args) -> family env name args []
  | Indexed (name, args, indices) -> family env name args indices

and family env name args indices =
  let decl = find "family" name env.families in
  let args = List.map (annotation env) args in
  ignore (zip name decl.params args);
  let indices =
    zip (name ^ " indices") decl.indices indices
    |> List.map (fun ((_, ty), value) -> term env ty value)
  in
  if indices = [] then Data (name, args) else Indexed (name, args, indices)

let extend initial declarations =
  let families =
    List.map (fun decl -> decl.family, decl) declarations @ initial.families
  in
  let initial = { initial with families } in
  List.iter (fun (decl : data_decl) ->
    distinct decl.params;
    distinct decl.labels;
    distinct (List.map fst decl.constructors);
    let env = { initial with params = decl.params } in
    let validate binders =
      distinct (List.map fst binders);
      List.iter (fun (_, ty) -> sort env (annotation env ty)) binders in
    validate decl.indices;
    List.iter (fun (tag, signature) ->
      let locals, fields, result = constructor_parts signature in
      validate locals;
      let local = List.fold_left (fun ctx (name, ty) ->
        bind ctx name Erased ty (Variable (fresh ctx "$"))) env locals in
      (match annotation local result with
      | Data (name, args) | Indexed (name, args, _) when name = decl.family &&
          args = List.map (fun param -> Param param) decl.params -> ()
      | _ -> fail "%s must return %s with unchanged type parameters" tag decl.family);
      List.iter (fun ty -> ignore (annotation local ty)) fields
    ) decl.constructors) declarations;
  initial

let create declarations =
  extend
    { totals = Hashtbl.create 8; families = []; params = []; locals = []; equations = ref []; solutions = ref []; serial = ref 0 }
    declarations