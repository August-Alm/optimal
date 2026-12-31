open Ast

type value = { symbol : string; parameters : string list; ty : ty }
and family = { declaration : data_decl; abstract : bool; expansion : ty option [@default None] }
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

let map_ty ?symbol rename = Substitution.apply ~rename ?symbol ~builtin:primitive []

let map_decl rename decl =
  let binders = List.map (fun (name, ty) -> name, map_ty rename ty) in
  { decl with family = rename decl.family; indices = binders decl.indices;
    constructors = List.map (fun (tag, signature) ->
      tag, map_ty rename signature) decl.constructors }

let map_entries fn = List.map (fun (name, entry) -> name, fn entry)

let rec rename symbols families scope =
  { values = map_entries (fun value -> { value with symbol = symbols value.symbol;
      ty = map_ty ~symbol:symbols families value.ty }) scope.values;
    types = map_entries (fun entry -> { entry with declaration = map_decl families entry.declaration;
      expansion = Option.map (map_ty ~symbol:symbols families) entry.expansion }) scope.types;
    modules = map_entries (rename symbols families) scope.modules;
    signatures = map_entries (rename symbols families) scope.signatures;
    application = Option.map (fun (arg, prefix, result) ->
      rename symbols families arg, symbols prefix, rename symbols families result) scope.application }