open Optimal
open Ast

type symbol = { label : string; kind : int; detail : string; origin : string }
let symbol ?(origin = "") kind label detail = { label; kind; detail; origin }

let parameters = function [] -> "" | names -> "<" ^ String.concat ", " names ^ ">"

let symbols (scope : Interface.t) =
  let values = List.map (fun (name, (value : Interface.value)) ->
    symbol ~origin:value.symbol 3 name
      ("val " ^ name ^ parameters value.parameters ^ ": " ^ show_type value.ty)) scope.values in
  let types = List.concat_map (fun (name, (entry : Interface.family)) ->
    let decl = entry.declaration in
    let constructors = if entry.abstract then [] else List.map (fun (tag, ty) ->
      symbol ~origin:(Filename.remove_extension decl.family ^ "." ^ tag) 4 tag
        (tag ^ ": " ^ show_type ty)) decl.constructors in
    symbol ~origin:decl.family 7 name ("type " ^ name ^ parameters decl.params) :: constructors) scope.types in
  let modules = List.map (fun (name, _) -> symbol 9 name ("module " ^ name)) scope.modules in
  let signatures = List.map (fun (name, _) -> symbol 8 name ("signature " ^ name)) scope.signatures in
  values @ types @ modules @ signatures

let identifier = function 'a'..'z' | 'A'..'Z' | '0'..'9' | '_' -> true | _ -> false

let cursor text line character hover =
  let rec start pos remaining = if remaining = 0 then pos else
    start (String.index_from text pos '\n' + 1) (remaining - 1) in
  let base = start 0 line in
  let rec offset pos units quoted escaped =
    if units = 0 then (if quoted then raise Not_found else pos)
    else if units < 0 || pos >= String.length text || text.[pos] = '\n' then raise Not_found
    else if not quoted && text.[pos] = '/' && pos + 1 < String.length text && text.[pos+1] = '/' then raise Not_found
    else
      let decoded = String.get_utf_8_uchar text pos in
      let width = if Uchar.to_int (Uchar.utf_decode_uchar decoded) > 0xffff then 2 else 1 in
      offset (pos + Uchar.utf_decode_length decoded) (units - width)
        (if not escaped && text.[pos] = '"' then not quoted else quoted)
        (quoted && not escaped && text.[pos] = '\\') in
  let pos = offset base character false false in
  let rec left predicate index =
    if index > base && predicate text.[index-1] then left predicate (index-1) else index in
  let rec right index =
    if index < String.length text && identifier text.[index] then right (index+1) else index in
  let first = left identifier pos and last = right pos in
  let begin_path = left (fun ch -> identifier ch || ch = '.') first in
  let owner = if begin_path = first then "" else String.sub text begin_path (first - begin_path - 1) in
  let prefix = String.sub text first ((if hover then last else pos) - first) in
  base, begin_path, last, owner, prefix

let local name = function
  | None -> symbol 6 name name
  | Some ty -> symbol 6 name (name ^ ": " ^ show_type ty)

exception Found of Interface.t * symbol list

let rec visit scope marker locals expr =
  let walk = visit scope marker locals in
  let bind name ty = visit scope marker (local name ty :: locals) in
  let many names = visit scope marker (List.map (fun name -> local name None) names @ locals) in
  match expr with
  | Name (name, _) when name = marker -> raise (Found (scope, locals))
  | Name _ | Literal _ | Impossible -> ()
  | Lam (name, ty, body) | Ghost (name, ty, body) -> bind name (Some ty) body
  | Lambda (name, body) -> bind name None body
  | Bind (name, ty, value, body) -> walk value; bind name ty body
  | Unpack (names, value, _, body) -> walk value; many names body
  | Match (_, value, _, arms) -> walk value;
      List.iter (fun (_, indices, names, body) -> many (indices @ names) body) arms
  | Do (_, body) | Inst (body, _) | Project (_, body, _) -> walk body
  | App (fn, arg) | Binary (_, fn, arg) -> walk fn; walk arg
  | If (cond, yes, no) -> walk cond; walk yes; walk no
  | Con (_, _, _, fields) | Tuple (_, fields) -> List.iter walk fields
  | Record (_, fields) -> List.iter (fun (_, value) -> walk value) fields

let scope ~imports ~name text base first last =
  let marker = Printf.sprintf "__optml_cursor_%d__" first in
  let before = String.sub text 0 first in
  let patched = before ^ marker ^ String.sub text last (String.length text - last) in
  let parse (source, probe) =
    let items, main = try let program = Lang.parse source in program.items, Some program.main
      with Lang.Error _ -> Lang.library source, None in
    let on_group (env : Interface.t) group = List.iter (fun member ->
      if member.name = marker then begin
        let label = String.sub text first (last-first) in
        let value = List.assoc marker env.values in
        let origin = Filename.remove_extension value.symbol ^ "." ^ label in
        let item = symbol ~origin 3 label
          ("val " ^ label ^ parameters group.params ^ ": " ^ show_type member.signature) in
        raise (Found ({env with values = List.remove_assoc marker env.values}, [item]))
      end;
      visit env marker [] member.body) group.members in
    let _, env, _ = Elaborate.run ~on_group (imports items).Imports.libraries name items in
    Option.iter (visit env marker []) main;
    if probe then raise Not_found;
    env, [] in
  let rec attempt = function
    | [] -> Interface.empty, []
    | source :: rest -> try parse source with
        | Found (env, locals) -> env, locals
        | Not_found | Lang.Error _ | Source.Resolution _ | Types.Error _ | Sys_error _ -> attempt rest in
  let rec previous stop =
    if stop = 0 then "" else
    let start = match String.rindex_from_opt text (stop-2) '\n' with Some index -> index+1 | None -> 0 in
    if text.[start] = ' ' || text.[start] = '\t' || text.[start] = '\n' then previous start
    else String.sub text 0 start in
  attempt [patched, true; before ^ marker, true; String.sub text 0 base, false;
           text, false; previous base, false]

type declaration = { path : string; line : int; item : symbol; comment : string }

let markdown text =
  let lines = String.split_on_char '\n' text in
  let indent line =
    let rec count pos =
      if pos = String.length line then max_int
      else match line.[pos] with ' ' | '\t' | '\r' -> count (pos+1) | _ -> pos in
    count 0 in
  let margin = List.fold_left (fun width line -> min width (indent line)) max_int (List.tl lines) in
  let strip line =
    let start = min margin (String.length line) in
    String.sub line start (String.length line - start) in
  String.concat "\n" (List.hd lines :: List.map strip (List.tl lines)) |> String.trim

let declarations text =
  let lines = Array.of_list (String.split_on_char '\n' text) in
  let spans = Hashtbl.create 16 in
  let rec collect = function
    | Named _ -> ()
    | Arrow (_, _, result) -> collect result
    | Sig specs -> List.iter (function
        | Value (name, _, _) -> Option.iter (fun (span : Information.span) ->
            Hashtbl.replace spans (span.first.line-1) (span.last.line-1)) (Source.identifier_span name)
        | Submodule (_, spec) -> collect spec
        | _ -> ()) specs in
  (try Source.with_file "" (fun () -> collect (Lang.signature text).spec) with
    | Information.Error _ | Lang.Error _ | Types.Error _ | Source.Resolution _ -> ());
  let blocks = Hashtbl.create 8 in
  let on_doc (start : Lexing.position) (stop : Lexing.position) body =
    Hashtbl.replace blocks (stop.pos_lnum-1) (start.pos_lnum-1, markdown body) in
  let rec comments index acc =
    if index < 0 then String.concat "\n" acc else
    match Hashtbl.find_opt blocks index with
    | Some (first, body) -> comments (first-1) (body :: acc)
    | None ->
    let line = String.trim lines.(index) in
    if String.starts_with ~prefix:"//" line then
      comments (index-1) (String.trim (String.sub line 2 (String.length line - 2)) :: acc)
    else String.concat "\n" acc in
  let buffer = Lexing.from_string "" in
  let next = Lexer.supplier ~on_doc (Sedlexing.Utf8.from_string text) in
  let entries = ref [] and stack = ref [] and pending = ref None in
  let rec scan () =
    let token = next buffer in
    let line = buffer.lex_start_p.pos_lnum - 1 in
    let add kind =
      let label = match next buffer with
        | Parser.TAG name | NAME name -> name | RETURN -> "return" | _ -> "" in
      if label <> "" then begin
        let path = String.concat "." (List.rev (label :: !stack)) in
        let stop = Option.value (Hashtbl.find_opt spans line) ~default:line in
        let detail = Array.sub lines line (stop-line+1) |> Array.to_list |> String.concat "\n" |> String.trim in
        let detail, trailing = match String.index_opt detail '/' with
          | Some pos when pos + 1 < String.length detail && detail.[pos+1] = '/' ->
              String.trim (String.sub detail 0 pos), [String.trim (String.sub detail (pos+2) (String.length detail-pos-2))]
          | _ -> detail, [] in
        let item = symbol kind label detail in
        entries := { path; line; item; comment = comments (line-1) trailing } :: !entries;
        if kind = 9 then pending := Some label
      end in
    match token with
    | Parser.EOF -> ()
    | _ ->
        (match token with
         | VAL -> add 3 | TYPE -> add 7 | BAR -> add 4 | MODULE -> add 9 | SIGNATURE -> add 8
         | SIG -> Option.iter (fun name -> stack := name :: !stack) !pending; pending := None
         | END -> stack := List.drop 1 !stack
         | EQUAL -> pending := None
         | _ -> ());
        scan () in
  (try scan () with Lang.Error _ | Sedlexing.MalFormed -> ());
  !entries

let candidates ~imports ~signature ~file ~text ~line ~character ~hover =
  let base, first, last, owner, prefix = cursor text line character hover in
  let stem = Filename.remove_extension file in
  let name = String.capitalize_ascii (Filename.basename stem) in
  let interface = Filename.check_suffix file ".opti" in
  let libraries = ref [] in
  let imports items =
    let loaded = imports items in
    libraries := loaded.Imports.libraries;
    loaded in
  let cache = Hashtbl.create 4 in
  let docs key = match Hashtbl.find_opt cache key with
    | Some entries -> entries
    | None ->
        let entries = match signature key with
          | Some source -> declarations source
          | None -> match List.find_opt (fun (lib : Artifact.t) -> lib.name = key) !libraries with
            | None -> []
            | Some lib -> declarations lib.signature_text in
        Hashtbl.add cache key entries; entries in
  let local_docs = docs name in
  let source = if interface then Option.value (signature "") ~default:"" else text in
  let env, locals = if interface then scope ~imports ~name source (String.length source) 0 0
    else scope ~imports ~name text base first last in
  let visible = if owner = "" then
      locals @ symbols env @ List.map (fun name -> symbol 7 name ("type " ^ name)) ["int";"bool";"float";"string";"unit"]
    else symbols (Interface.path env owner) in
  let signature_items = if not interface || owner <> "" then [] else
    List.filter_map (fun entry ->
      if entry.line <= line && (entry.path = entry.item.label || entry.line = line) then
        Some {entry.item with origin = name ^ "." ^ entry.path} else None) local_docs in
  let detail item =
    let key, path = match String.split_on_char '.' item.origin with
      | root :: rest when rest <> [] -> root, String.concat "." (List.filter ((<>) "$body") rest)
      | _ -> name, item.label in
    if item.kind = 6 then item, "" else
    match List.find_opt (fun entry -> entry.path = path) (docs key) with
    | Some entry -> { item with detail = entry.item.detail }, entry.comment
    | None -> item, "" in
  let seen = Hashtbl.create 32 in
  let matches item =
    if item.label = "_" || String.starts_with ~prefix:"$" item.label || Hashtbl.mem seen item.label ||
       (if hover then item.label <> prefix else not (String.starts_with ~prefix item.label)) then None
    else begin Hashtbl.add seen item.label (); Some (detail item) end in
  List.filter_map matches (signature_items @ visible) |> List.sort (fun (left, _) (right, _) -> String.compare left.label right.label)