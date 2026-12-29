open Artifact

type t = {
  libraries : Artifact.t list;
  requires : (string * string) list;
  declarations : Ast.data_decl list;
  names : (string list * int) list;
  schemes : (int array * Scheme.t) array;
  exports : (string, member) Hashtbl.t;
}

let family_names declarations = List.map (fun decl -> decl.Ast.family) declarations

let create (libraries : Artifact.t list) =
  let requires = List.map (fun (lib : Artifact.t) -> lib.name, fingerprint lib) libraries in
  Desugar.distinct "library" (List.map fst requires);
  List.iter (fun (lib : Artifact.t) ->
    List.iter (fun (name, expected) ->
      match List.assoc_opt name requires with
      | None -> Desugar.fail "%s requires library %s" lib.name name
      | Some actual when actual <> expected -> Desugar.fail "%s requires a different build of %s" lib.name name
      | Some _ -> ()) lib.requires) libraries;
  let declarations = List.concat_map (fun (lib : Artifact.t) -> lib.declarations) libraries |> Tuples.merge in
  let families = family_names declarations in
  Desugar.distinct "family" families;
  let exports = Hashtbl.create 16 in
  let collect (lib : Artifact.t) =
    let mapping = Array.map (fun family -> match Desugar.index families family with
      | Some index -> index
      | None -> Desugar.fail "missing family %s" family) lib.families in
    List.map (fun group ->
      let names = List.map (fun (member : member) ->
        if Hashtbl.mem exports member.name then Desugar.fail "duplicate export %s" member.name;
        Hashtbl.add exports member.name member;
        member.name) group.members in
      (names, group.scheme.arity), (mapping, group.scheme)) lib.groups
  in
  let names, schemes = List.concat_map collect libraries |> List.split in
  { libraries; requires; declarations; names; schemes = Array.of_list schemes; exports }

let linked imports state index params =
  if index < 0 || index >= Array.length imports.schemes then raise (Types.Error "unknown group");
  let mapping, scheme = imports.schemes.(index) in
  Scheme.instantiate mapping scheme state params

let name imports index member = List.nth (fst (List.nth imports.names index)) member

let member imports name = match Hashtbl.find_opt imports.exports name with
  | Some member -> member
  | None -> Desugar.fail "unresolved export %s" name

let export imports name = (member imports name).implementation

let select imports names =
  let rec include_library selected key =
    if List.mem key selected then selected else
    let lib = List.find (fun (lib : Artifact.t) -> lib.name = key) imports.libraries in
    List.fold_left (fun acc (name, _) -> include_library acc name) (key :: selected) lib.requires
  in
  let selected = List.fold_left include_library [] names in
  create (List.filter (fun (lib : Artifact.t) -> List.mem lib.name selected) imports.libraries)