module Ast = Ast
exception Error = Lexer.Error

module Engine = Parser.MenhirInterpreter

let expected checkpoint position =
  let open Parser in
  let choices = [THEN, "`then`"; ELSE, "`else`"; WITH, "`with`"; FAT_ARROW, "`=>`";
    RPAREN, "`)`"; RBRACE, "`}`"; END, "`end`"; DEDENT, "the end of a block";
    NEWLINE, "a new line"; EQUAL, "`=`"; COLON, "`:`";
    BAR, "`|`"; PIPE, "`|>`"; MAIN, "`main`"; NAME "value", "a name"; NUMBER 0, "a number";
    LPAREN, "`(`"; TAG "Tag", "a constructor or module"; INDENT, "an indented block";
    TOTAL, "`@total`"; DEF, "`def`"; EOF, "end of input"] in
  let accepts (token, label) =
    try if Engine.acceptable checkpoint token position then Some label else None
    with Types.Error _ | Source.Resolution _ | Information.Error _ -> None in
  match List.filter_map accepts choices |> List.take 5 with
  | [] -> []
  | [option] -> ["expected " ^ option]
  | options -> ["expected one of: " ^ String.concat ", " options]

let parse_with entry input =
  let buffer = Lexing.from_string "" in
  let next = Lexer.supplier input in
  let token = ref Parser.EOF and definition = ref None and after_def = ref false in
  let supplier () =
    token := next buffer;
    (match !token with DEF | AND | TYPE | EXTERNAL | VAL | MODULE | SIGNATURE -> definition := None | _ -> ());
    if !after_def then definition := (match !token with NAME name -> Some name | MAIN -> Some "main" | _ -> None);
    after_def := (!token = DEF || !token = AND || !token = VAL || !token = TYPE || !token = EXTERNAL);
    !token, buffer.lex_start_p, buffer.lex_curr_p in
  let fail ?notes ?help code first last message =
    if Source.active () then Information.fail ~span:(Source.span first last) ?definition:!definition ?notes ?help ~code message
    else Lexer.fail first message in
  let syntax checkpoint _ =
      let what, help = match !token with
        | EOF -> "end of input", Some "check for an unfinished expression or a missing closing delimiter"
        | INDENT -> "indentation", Some "align this line with the enclosing block"
        | DEDENT -> "end of block", Some "check the indentation and the preceding expression"
        | NEWLINE -> "new line", Some "check whether the preceding expression is complete"
        | STRING _ -> "string literal", None
        | _ ->
            let text = Sedlexing.Utf8.lexeme input in
            (if text = "" then "token" else "`" ^ text ^ "`"), None in
        let notes = if Source.active () then expected checkpoint buffer.lex_start_p else [] in
        fail ~notes ?help "E0110" buffer.lex_start_p buffer.lex_curr_p ("unexpected " ^ what) in
      try Engine.loop_handle_undo Fun.id syntax supplier (entry buffer.lex_curr_p) with
  | Lexer.Error (first, message) -> fail "E0100" first first message
  | (Types.Error message | Source.Resolution message) when Source.active () ->
      fail "E0111" buffer.lex_start_p buffer.lex_curr_p message
  | Sedlexing.MalFormed when not (Source.active ()) -> Lexer.fail buffer.lex_curr_p "invalid UTF-8 source"

let invalid_utf8 text =
  let rec scan offset line column =
    if offset = String.length text then line, column else
    let decoded = String.get_utf_8_uchar text offset in
    if not (Uchar.utf_decode_is_valid decoded) then line, column
    else if text.[offset] = '\n' then scan (offset + 1) (line + 1) 1
    else scan (offset + Uchar.utf_decode_length decoded) line (column + 1) in
  let line, column = scan 0 1 1 in
  let position = { Lexing.dummy_pos with pos_lnum = line; pos_bol = 0; pos_cnum = column - 1 } in
  if Source.active () then Information.fail ~span:(Source.span position position) ~code:"E0101" "invalid UTF-8 source"
  else Lexer.fail position "invalid UTF-8 source"

let parse_input input =
  try parse_with Parser.Incremental.program input with Sedlexing.MalFormed ->
    let first, last = Sedlexing.lexing_positions input in
    Information.fail ~span:(Source.span first last) ~code:"E0101" "invalid UTF-8 source"

let read entry text =
  try parse_with entry (Sedlexing.Utf8.from_string text) with Sedlexing.MalFormed -> invalid_utf8 text

let parse = read Parser.Incremental.program
let library = read Parser.Incremental.library
type interface_file = { spec : Ast.signature; text : string }

let signature text = { spec = read Parser.Incremental.interface_file text; text }