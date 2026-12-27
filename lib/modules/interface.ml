open Ast

type value = { symbol : string; parameters : string list; ty : ty }
and family = { declaration : data_decl; abstract : bool }
and t = {
  values : (string * value) list;
  types : (string * family) list;
  modules : (string * t) list;
  signatures : (string * t) list;
  application : (t * string * t) option;
} [@@deriving yojson]

let empty = { values = []; types = []; modules = []; signatures = []; application = None }
let join prefix name = prefix ^ "." ^ name

let find kind name entries = match List.assoc_opt name entries with
  | Some entry -> entry
  | None -> Desugar.fail "unknown %s %s" kind name

let path scope name =
  List.fold_left (fun current part -> find "module" part current.modules)
    scope (String.split_on_char '.' name)

let owner scope name = match String.rindex_opt name '.' with
  | None -> scope, name
  | Some dot -> path scope (String.sub name 0 dot),
      String.sub name (dot + 1) (String.length name - dot - 1)

let overlay first rest =
  let merge left right = left @ List.filter (fun (key, _) -> not (List.mem_assoc key left)) right in
  { values = merge first.values rest.values; types = merge first.types rest.types;
    modules = merge first.modules rest.modules; signatures = merge first.signatures rest.signatures;
    application = None }

let map_ty rename = Substitution.apply ~rename ~builtin:primitive []

let map_decl rename decl =
  let binders = List.map (fun (name, ty) -> name, map_ty rename ty) in
  { decl with family = rename decl.family; indices = binders decl.indices;
    rules = List.map (fun (tag, (locals, result)) -> tag, (binders locals, map_ty rename result)) decl.rules;
    constructors = List.map (fun (tag, fields) ->
      tag, List.map (map_ty rename) fields) decl.constructors }

let map_entries fn = List.map (fun (name, entry) -> name, fn entry)

let rec rename symbols families scope =
  { values = map_entries (fun value -> { value with symbol = symbols value.symbol;
      ty = map_ty families value.ty }) scope.values;
    types = map_entries (fun entry -> { entry with declaration = map_decl families entry.declaration }) scope.types;
    modules = map_entries (rename symbols families) scope.modules;
    signatures = map_entries (rename symbols families) scope.signatures;
    application = Option.map (fun (arg, prefix, result) ->
      rename symbols families arg, symbols prefix, rename symbols families result) scope.application }