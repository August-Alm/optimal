open Optimal

let read file = In_channel.with_open_bin file In_channel.input_all
let write file render = Out_channel.with_open_bin file render

let rec declarations output name aliases (entries : Editor.declaration list) =
  match entries with
  | [] -> ()
  | entry :: rest ->
      let detail = entry.item.detail in
      Printf.fprintf output "## %s.%s\n\n```optml\n%s\n" name entry.path detail;
      if String.ends_with ~suffix:"-> sig" detail then
        output_string output "  // Members listed below\nend\n";
      let rec constructors = function
        | (ctor : Editor.declaration) :: tail when ctor.item.kind = 4 && ctor.comment = "" ->
            Printf.fprintf output "  %s\n" ctor.item.detail;
            constructors tail
        | remaining -> remaining in
      let remaining = if entry.item.kind = 7 then constructors rest else rest in
      output_string output "```\n\n";
      if entry.comment <> "" then Printf.fprintf output "%s\n\n" entry.comment;
      (match List.assoc_opt entry.path aliases with
       | None -> ()
       | Some target ->
           let root = List.hd (String.split_on_char '.' target) in
           Printf.fprintf output "See [%s](%s.md).\n\n" target (String.uncapitalize_ascii root));
      declarations output name aliases remaining

let page summary file =
  let name = Filename.remove_extension file |> String.capitalize_ascii in
  let source = Filename.concat "stdlib" file in
  let text = read source in
  let signature = try Lang.signature text with Lang.Error (pos, message) ->
    failwith (Printf.sprintf "%s:%d: %s" source pos.pos_lnum message) in
  let aliases = match signature.spec with
    | Ast.Sig specs -> List.filter_map (function
        | Ast.Export_module (key, target) -> Some (key, target)
        | _ -> None) specs
    | _ -> [] in
  let entries = List.rev (Editor.declarations text) in
  let target = "reference/" ^ Filename.remove_extension file ^ ".md" in
  Printf.fprintf summary "  - [%s](%s)\n" name target;
  write (Filename.concat "docs/src" target) (fun output ->
    Printf.fprintf output "# %s\n\n" name;
    declarations output name aliases entries)

let () =
  if not (Sys.file_exists "docs/src/reference") then Sys.mkdir "docs/src/reference" 0o755;
  write "docs/src/SUMMARY.md" (fun summary ->
    String.split_on_char '\n' (read "docs/contents.md") |> List.iter (function
      | "{{reference}}" ->
          Sys.readdir "stdlib" |> Array.to_list
          |> List.filter (fun file -> Filename.check_suffix file ".opti")
          |> List.sort String.compare |> List.iter (page summary)
      | line -> Printf.fprintf summary "%s\n" line))