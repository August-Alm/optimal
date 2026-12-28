let imports ?(directories = []) ?(fallback = []) source files items =
  let loaded = ref (List.map (fun file -> file, Artifact.load file) files) in
  let rec require from name =
    if not (List.exists (fun (_, (lib : Artifact.t)) -> lib.name = name) !loaded) then begin
      let filename = String.uncapitalize_ascii name ^ ".olib" in
      let search = directories @ (Filename.dirname from :: fallback) in
      let candidates = List.map (fun dir -> Filename.concat dir filename) search in
      let file = Option.value (List.find_opt Sys.file_exists candidates) ~default:(List.hd candidates) in
      let lib = Artifact.load file in
      if lib.name <> name then Desugar.fail "%s contains %s, expected %s" file lib.name name;
      loaded := (file, lib) :: !loaded;
      dependencies (file, lib)
    end
  and dependencies (file, (lib : Artifact.t)) =
    List.iter (fun (name, _) -> require file name) lib.requires
  in
  let rec visit = function
    | Ast.Import name -> require source name
    | Module (_, expr) -> visit_module expr
    | _ -> ()
  and visit_module = function
    | Ast.Structure items -> List.iter visit items
    | Functor (_, _, expr) | Seal (expr, _) | Apply (expr, _) -> visit_module expr
    | Path _ -> ()
  in
  List.iter dependencies !loaded;
  List.iter visit items;
  Imports.create (List.map snd !loaded)