open Optimal
open Yojson.Safe.Util

type document = { uri : string; text : string; version : Yojson.Safe.t }
type state = {
  documents : (string, document) Hashtbl.t;
  mutable directories : string list;
  fallback : string list;
  mutable initialized : bool;
  mutable shutdown : bool;
}

let create fallback =
  { documents = Hashtbl.create 16; directories = []; fallback; initialized = false; shutdown = false }

let path uri =
  if not (String.starts_with ~prefix:"file:///" uri) then invalid_arg "expected a local file URI";
  let out = Buffer.create (String.length uri) in
  let rec decode offset =
    if offset = String.length uri then Buffer.contents out
    else if uri.[offset] = '%' then begin
      Buffer.add_char out (Char.chr (int_of_string ("0x" ^ String.sub uri (offset + 1) 2)));
      decode (offset + 3)
    end else begin Buffer.add_char out uri.[offset]; decode (offset + 1) end in
  decode 7

let file_uri file =
  let out = Buffer.create 128 in
  Buffer.add_string out "file://";
  String.iter (function
    | ('a'..'z' | 'A'..'Z' | '0'..'9' | '/' | '-' | '_' | '.' | '~') as ch -> Buffer.add_char out ch
    | ch -> Printf.bprintf out "%%%02X" (Char.code ch)) file;
  Buffer.contents out

let read state file = match Hashtbl.find_opt state.documents file with
  | Some doc -> doc.text
  | None -> In_channel.with_open_bin file In_channel.input_all

let exists state file = Hashtbl.mem state.documents file || Sys.file_exists file

let range text (span : Information.span) =
  let lines = String.split_on_char '\n' text |> Array.of_list in
  let position (pos : Information.pos) =
    let line = max 0 (min (Array.length lines - 1) (pos.line - 1)) in
    let content = lines.(line) in
    let rec units offset remaining count =
      if remaining <= 0 || offset >= String.length content then count else
      let decoded = String.get_utf_8_uchar content offset in
      let width = if Uchar.to_int (Uchar.utf_decode_uchar decoded) > 0xffff then 2 else 1 in
      units (offset + Uchar.utf_decode_length decoded) (remaining - 1) (count + width) in
    `Assoc ["line", `Int line; "character", `Int (units 0 (pos.column - 1) 0)] in
  `Assoc ["start", position span.first; "end", position span.last]

let diagnostic state file (info : Information.t) =
  let point = Information.{ line = 1; column = 1 } in
  let span = Option.value info.span ~default:Information.{ file; first = point; last = point } in
  let source file = try read state file with Sys_error _ -> "" in
  let related ((label : Information.span), message) =
    let location = `Assoc ["uri", `String (file_uri label.file); "range", range (source label.file) label] in
    `Assoc ["location", location; "message", `String message] in
  let message = String.concat "\n" (info.message :: info.notes @ Option.to_list info.help) in
  `Assoc ["range", range (source file) span; "severity", `Int 1; "source", `String "OptML";
          "code", `String info.code; "message", `String message;
          "relatedInformation", `List (List.map related info.labels)]

let publish state file reports =
  let uri, version = match Hashtbl.find_opt state.documents file with
    | Some doc -> doc.uri, ["version", doc.version]
    | None -> file_uri file, [] in
  `Assoc ["jsonrpc", `String "2.0"; "method", `String "textDocument/publishDiagnostics";
          "params", `Assoc (["uri", `String uri;
                             "diagnostics", `List (List.map (diagnostic state file) reports)] @ version)]

let check state file =
  let base = Filename.remove_extension file in
  let source = base ^ ".opt" and signature_file = base ^ ".opti" in
  let imports items = Load.imports ~directories:state.directories ~fallback:state.fallback source [] items in
  let compile () =
    if exists state signature_file then begin
      let signature = Source.in_file signature_file (fun () -> Lang.signature (read state signature_file)) in
      if exists state source then begin
        let items = Lang.library (read state source) in
        ignore (Package.library ~name:(Filename.basename base) ~signature_file ~signature (imports items) items)
      end
    end else begin
      let program = Lang.parse (read state source) in
      ignore (Compile.client ~stage:Fold.Off (imports program.items) program)
    end in
  let reports = try match Source.check source compile with Ok () -> [] | Error errors -> errors with
    | Sys_error message -> [Information.make ~code:"E0121" message]
    | exn -> [Information.internal ~stage:"checking" (Printexc.to_string exn)] in
  let target (info : Information.t) = match info.span with
    | Some span when span.file = signature_file || span.file = source -> span.file
    | _ -> file in
  [source; signature_file] |> List.filter_map (fun name ->
    let errors = List.filter (fun info -> target info = name) reports in
    if errors <> [] || exists state name then Some (publish state name errors) else None)

let field key = function `Assoc pairs -> Option.value (List.assoc_opt key pairs) ~default:`Null | _ -> `Null

let handle state message =
  let id = field "id" message and params = field "params" message in
  let reply key value = if id = `Null then [] else [`Assoc ["jsonrpc", `String "2.0"; "id", id; key, value]] in
  let result = reply "result" in
  let error code text = reply "error" (`Assoc ["code", `Int code; "message", `String text]) in
  let doc = field "textDocument" params in
  let uri () = field "uri" doc |> to_string in
  let update text =
    let uri = uri () in
    let file = path uri and version = field "version" doc in
    Hashtbl.replace state.documents file { uri; text; version };
    check state file in
  try match field "method" message with
  | `String "exit" -> exit (if state.shutdown then 0 else 1)
  | _ when state.shutdown -> error (-32600) "Server has shut down"
  | `String "initialize" when not state.initialized ->
      let root = match field "rootUri" params with
        | `String uri when String.starts_with ~prefix:"file:///" uri -> path uri
        | _ -> Sys.getcwd () in
      let absolute dir = if Filename.is_relative dir then Filename.concat root dir else dir in
      let paths = match field "libraryPaths" (field "initializationOptions" params) with
        | `List paths -> List.map (fun value -> absolute (to_string value)) paths
        | _ -> [] in
      state.directories <- paths @ [absolute "_build/default/stdlib/compiled"];
      state.initialized <- true;
      let sync = `Assoc ["openClose", `Bool true; "change", `Int 1; "save", `Bool true] in
      result (`Assoc ["capabilities", `Assoc ["textDocumentSync", sync];
                      "serverInfo", `Assoc ["name", `String "OptML"]])
  | _ when not state.initialized -> error (-32002) "Server not initialized"
  | `String "shutdown" -> state.shutdown <- true; result `Null
  | `String "textDocument/didOpen" -> update (field "text" doc |> to_string)
  | `String "textDocument/didChange" ->
      (match List.rev (field "contentChanges" params |> to_list) with
       | change :: _ -> update (field "text" change |> to_string)
       | [] -> [])
  | `String "textDocument/didSave" -> check state (path (uri ()))
  | `String "textDocument/didClose" ->
      let file = path (uri ()) in
      let base = Filename.remove_extension file in
      let other = base ^ (if Filename.check_suffix file ".opti" then ".opt" else ".opti") in
      let clear = publish state file [] in
      Hashtbl.remove state.documents file;
      if Hashtbl.mem state.documents other then clear :: check state other
      else if Sys.file_exists other then [clear; publish state other []] else [clear]
  | `String method_name -> error (-32601) ("No such method: " ^ method_name)
  | _ -> []
  with Type_error (why, _) | Invalid_argument why | Failure why -> error (-32602) why