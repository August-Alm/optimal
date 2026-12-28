type pos = { line : int; column : int }
type span = { file : string; first : pos; last : pos }
type blame = Program | Compiler
type t = {
  blame : blame;
  code : string;
  message : string;
  span : span option;
  definition : string option;
  labels : (span * string) list;
  notes : string list;
  help : string option;
}

exception Error of t list

let make ?span ?definition ?(labels = []) ?(notes = []) ?help ~code message =
  { blame = Program; code; message; span; definition; labels; notes; help }

let fail ?span ?definition ?labels ?notes ?help ~code message =
  raise (Error [make ?span ?definition ?labels ?notes ?help ~code message])

let internal ?span ?definition ?(notes = []) ~stage message =
  let notes = notes @ ["this is a fault of the compiler, not of the program"] in
  { (make ?span ?definition ~notes ~code:"E0900" (stage ^ ": " ^ message)) with blame = Compiler }

let locate span info = match info.span with
  | None -> { info with span = Some span } | Some _ -> info

let within definition info = match info.definition with
  | None -> { info with definition = Some definition } | Some _ -> info

let context enrich run =
  try run () with Error reports -> raise (Error (List.map enrich reports))

let located span = context (locate span)

let of_positions (first : Lexing.position) last =
  let pos (point : Lexing.position) =
    { line = max 1 point.pos_lnum; column = max 1 (point.pos_cnum - point.pos_bol + 1) } in
  { file = first.pos_fname; first = pos first; last = pos last }

let join left right = { left with last = right.last }

let distance left right = String.edit_distance left right

let suggest name candidates =
  let limit = min (String.length name - 1) (max 1 (String.length name / 3)) in
  List.filter_map (fun candidate ->
    let cost = distance name candidate in
    if cost > 0 && cost <= limit then Some (cost, candidate) else None) candidates
  |> List.sort_uniq compare |> List.find_map (fun (_, name) -> Some name)

let did_you_mean name candidates =
  Option.map (Printf.sprintf "did you mean `%s`?") (suggest name candidates)

let place span = Printf.sprintf "%s:%d:%d" span.file span.first.line span.first.column
let severity info = match info.blame with Program -> "error" | Compiler -> "internal error"
let brief info = info.code ^ " " ^ (match info.span with
  | None -> "" | Some span -> place span ^ ": ") ^ info.message

let characters text = String.fold_left (fun count byte ->
  if Char.code byte land 0xc0 = 0x80 then count else count + 1) 0 text

let render ?(source = fun _ -> None) info =
  let output = Buffer.create 256 in
  let line fmt = Printf.ksprintf (fun text -> Buffer.add_string output text; Buffer.add_char output '\n') fmt in
  line "%s[%s]: %s" (severity info) info.code info.message;
  let spans = Option.to_list info.span @ List.map fst info.labels in
  let width = List.fold_left (fun width span ->
    max width (String.length (string_of_int span.first.line))) 1 spans in
  let pad = String.make width ' ' in
  let header = List.filter_map Fun.id [Option.map place info.span;
    Option.map (fun name -> "in " ^ name) info.definition] in
  if header <> [] then line "%s--> %s" pad (String.concat ", " header);
  let shown = ref None in
  let snippet mark (span, message) =
    let number = span.first.line in
    match Option.bind (source span.file) (fun text ->
      List.nth_opt (String.split_on_char '\n' text) (number - 1)) with
    | None -> if message <> "" then line "%s = note: %s: %s" pad (place span) message
    | Some text ->
        if Option.map (fun primary -> primary.file) info.span <> Some span.file then
          line "%s::: %s" pad (place span);
        let text = String.map (function '\t' | '\r' -> ' ' | ch -> ch) text in
        if !shown <> Some (span.file, number) then begin
          line "%s |" pad;
          line "%*d | %s" width number text;
          shown := Some (span.file, number)
        end;
        let stop = if span.last.line = number then span.last.column else characters text + 1 in
        line "%s | %s%s%s" pad (String.make (max 0 (span.first.column - 1)) ' ')
          (String.make (max 1 (stop - span.first.column)) mark)
          (if message = "" then "" else " " ^ message) in
  Option.iter (fun span -> snippet '^' (span, "")) info.span;
  List.iter (snippet '-') info.labels;
  List.iter (line "%s = note: %s" pad) info.notes;
  Option.iter (line "%s = help: %s" pad) info.help;
  String.trim (Buffer.contents output)

let render_all ?source reports = String.concat "\n\n" (List.map (render ?source) reports)

let span_to_json span : Yojson.Safe.t =
  let pos point = `Assoc ["line", `Int point.line; "column", `Int point.column] in
  `Assoc ["file", `String span.file; "first", pos span.first; "last", pos span.last]

let to_json ?source info : Yojson.Safe.t =
  let text value = `String value in
  let optional fn = function Some value -> fn value | None -> `Null in
  let label (span, message) = `Assoc ["span", span_to_json span; "message", text message] in
  `Assoc ["severity", text (severity info); "code", text info.code; "message", text info.message;
          "span", optional span_to_json info.span; "definition", optional text info.definition;
          "labels", `List (List.map label info.labels); "notes", `List (List.map text info.notes);
          "help", optional text info.help; "rendered", text (render ?source info)]