open Parser

exception Error of Lexing.position * string

let fail pos message = raise (Error (pos, message))
let reject_tab input =
  fail (fst (Sedlexing.lexing_positions input)) "tabs are not allowed; use spaces or escape a tab as \\t in a string"
let lower = [%sedlex.regexp? 'a'..'z' | '_']
let name = [%sedlex.regexp? lower, Star (lower | '0'..'9')]
let tag = [%sedlex.regexp? 'A'..'Z', Star (lower | 'A'..'Z' | '0'..'9')]
let path = [%sedlex.regexp? tag, Star ('.', tag)]

let keyword = function
  | "import" -> IMPORT | "open" -> OPEN | "module" -> MODULE
  | "signature" -> SIGNATURE | "sig" -> SIG | "struct" -> STRUCT
  | "end" -> END | "functor" -> FUNCTOR | "val" -> VAL
  | "type" -> TYPE | "def" -> DEF | "and" -> AND | "external" -> EXTERNAL
  | "main" -> MAIN | "fun" -> FUN | "let" -> LET
  | "match" -> MATCH | "with" -> WITH
  | "do" -> DO | "return" -> RETURN
  | "true" -> TRUE | "false" -> FALSE
  | "if" -> IF | "then" -> THEN | "else" -> ELSE
  | text -> NAME text

let hex = [%sedlex.regexp? '0'..'9' | 'a'..'f' | 'A'..'F']

let string_literal input =
  let bytes = Buffer.create 32 in
  let escape_error () = fail (fst (Sedlexing.lexing_positions input)) "invalid string escape" in
  let rec read () = match%sedlex input with
    | '"' -> Buffer.contents bytes
    | '\\', ('"' | '\\' | 'n' | 'r' | 't' | '0') ->
        let char = match (Sedlexing.Utf8.lexeme input).[1] with
          | 'n' -> '\n' | 'r' -> '\r' | 't' -> '\t' | '0' -> '\000' | ch -> ch in
        Buffer.add_char bytes char; read ()
    | "\\x", hex, hex ->
        let digits = String.sub (Sedlexing.Utf8.lexeme input) 2 2 in
        Buffer.add_char bytes (Char.chr (int_of_string ("0x" ^ digits))); read ()
    | "\\u{", Plus hex, '}' ->
        let text = Sedlexing.Utf8.lexeme input in
        if String.length text > 10 then escape_error ();
        let code = int_of_string ("0x" ^ String.sub text 3 (String.length text - 4)) in
        if not (Uchar.is_valid code) then escape_error ();
        Buffer.add_utf_8_uchar bytes (Uchar.of_int code); read ()
    | '\t' -> reject_tab input
    | Plus (Compl ('"' | '\\' | '\n' | '\r' | '\t')) ->
        Buffer.add_string bytes (Sedlexing.Utf8.lexeme input); read ()
    | '\\' -> escape_error ()
    | _ -> fail (fst (Sedlexing.lexing_positions input)) "unterminated string literal" in
  read ()

let line_comment = [%sedlex.regexp? "//", Star (Compl ('\r' | '\n' | '\t'))]
let digits = [%sedlex.regexp? Plus ('0'..'9')]
let exponent = [%sedlex.regexp? ('e' | 'E'), Opt ('+' | '-'), digits]

let rec doc_comment input start buffer = match%sedlex input with
  | "*)" -> ()
  | eof -> fail start "unterminated documentation comment"
  | '\t' -> reject_tab input
  | Plus (Compl ('*' | '\t')) | '*' ->
      Option.iter (fun text -> Buffer.add_string text (Sedlexing.Utf8.lexeme input)) buffer;
      doc_comment input start buffer
  | _ -> assert false

let rec token ?on_doc input = match%sedlex input with
  | '\t' -> reject_tab input
  | Plus (' ' | '\r' | '\n') -> token ?on_doc input
  | line_comment -> token ?on_doc input
  | "(**" ->
      let start, _ = Sedlexing.lexing_positions input in
      (match on_doc with
       | None -> doc_comment input start None
       | Some emit ->
           let buffer = Buffer.create 80 in
           doc_comment input start (Some buffer);
           emit start (snd (Sedlexing.lexing_positions input)) (Buffer.contents buffer));
      token ?on_doc input
  | "@total" -> TOTAL
  | digits, (('.', Star ('0'..'9'), Opt exponent) | exponent) ->
      FLOAT (Primitive.float_bits (float_of_string (Sedlexing.Utf8.lexeme input)))
  | digits ->
      (match int_of_string_opt (Sedlexing.Utf8.lexeme input) with
       | Some value when value <= 1 lsl 59 -> NUMBER value
       | _ -> fail (fst (Sedlexing.lexing_positions input)) "integer outside signed 60-bit range")
  | "let!" -> LET_BANG | "match!" -> MATCH_BANG | "return!" -> RETURN_BANG
  | name -> keyword (Sedlexing.Utf8.lexeme input)
  | '\'', name -> PARAM (Sedlexing.Utf8.lexeme input)
  | tag -> TAG (Sedlexing.Utf8.lexeme input)
  | path, '.', name -> QNAME (Sedlexing.Utf8.lexeme input)
  | path, '.', tag -> PATH (Sedlexing.Utf8.lexeme input)
  | Opt (path, '.'), name, '.', tag ->
      let text = Sedlexing.Utf8.lexeme input in
      let dot = String.rindex text '.' in
      QUALIFIED (String.sub text 0 dot, String.sub text (dot + 1) (String.length text - dot - 1))
  | "->" -> ARROW | "=>" -> FAT_ARROW
  | '"' -> STRING ""
  | "++" -> CONCAT | "|>" -> PIPE
  | '+' -> PLUS | '-' -> MINUS | '/' -> SLASH | '%' -> PERCENT
  | "<=" -> LE | ">=" -> GE | "<>" | "!=" -> NE | "==" -> EQUAL_EQUAL
  | '=' -> EQUAL | ':' -> COLON | '*' -> STAR | ',' -> COMMA
  | '.' -> DOT | ';' -> SEMI
  | '(' -> LPAREN | ')' -> RPAREN | '[' -> LBRACKET | ']' -> RBRACKET
  | '{' -> LBRACE | '}' -> RBRACE
  | '<' -> LT | '>' -> GT | '|' -> BAR
  | eof -> EOF
  | _ -> fail (fst (Sedlexing.lexing_positions input)) "unexpected character"

let gap = [%sedlex.regexp? Star ' ']
let type_head = [%sedlex.regexp? gap, Star ('(', gap), Opt '\'', Opt (path, '.'), name, gap]

let starts_arguments input =
  let found = match%sedlex input with
    | type_head, Star (')', gap), ('>' | '<' | ',' | '(' | '*' | "->"),
      Star (name | tag | '.' | '\'' | ' ' | '(' | ')' | ',' | '<' | '*' | "->"), '>' -> true
    | type_head, Star (')', gap), '>' -> true
    | _ -> false
  in
  Sedlexing.rollback input;
  found

let starts_record input =
  let found = match%sedlex input with
    | Star (' ' | '\r' | '\n' | line_comment), name, gap, '=' -> true
    | _ -> false in
  Sedlexing.rollback input;
  found

type level = Root | InlineLet | Block | AlignedArms

let supplier ?on_doc input =
  let pending = Queue.create () and levels = Stack.create () in
  let previous = ref None and after_with = ref false in
  let after_concat = ref false in
  let do_header = ref None in
  let function_header = ref false in
  let accepts_args = ref false in
  let fill () =
    let next = token ?on_doc input in
    let first, last = Sedlexing.lexing_positions input in
    let next, last = match next with
      | STRING _ ->
          let bytes = string_literal input in
          STRING bytes, snd (Sedlexing.lexing_positions input)
      | _ -> next, last in
    let next = if next = LT && not (!accepts_args && starts_arguments input) then LESS else next in
    let next = if next = LBRACE && starts_record input then RECORD_OPEN else next in
    let column = first.pos_cnum - first.pos_bol in
    let emit symbol = Queue.add (symbol, first, first) pending in
    let close () =
      match snd (Stack.pop levels) with
      | Block | AlignedArms -> emit DEDENT
      | InlineLet | Root -> ()
    in
    let top () = fst (Stack.top levels) in
    let fresh_line = !previous <> Some first.pos_lnum in
    (match !do_header, next with
     | Some (`Body start), _ ->
       if next = EOF || not fresh_line then fail first "expected a new line and an indented block after `do M`";
       if column <= start then fail first "indent the block further than `do`";
       do_header := None
     | Some (`Module start), (TAG _ | PATH _) when not fresh_line -> do_header := Some (`Body start)
     | _, DO -> do_header := Some (`Module column)
     | _ -> do_header := None);
    let declaration = match next with
      | TYPE | TOTAL | DEF | AND | EXTERNAL | IMPORT | OPEN | MODULE | SIGNATURE | VAL | END -> true
      | _ -> false in
    if next = EOF then begin
      while Stack.length levels > 1 do close () done
    end else begin
      if Stack.is_empty levels then Stack.push (column, Root) levels;
      let continuation =
        ((next = PIPE || !after_concat) && column >= top ()) ||
        (!function_header && column > top () && not declaration) in
      if fresh_line && not continuation then begin
        if !after_with && next = BAR && column = top () then begin
          Stack.push (column, AlignedArms) levels;
          emit INDENT
        end else if column > top () then begin
          Stack.push (column, Block) levels;
          emit INDENT
        end else begin
          while Stack.length levels > 1 && column < top () do close () done;
          if column <> top () then fail first "dedent does not align with an enclosing block";
          while next <> BAR && snd (Stack.top levels) = AlignedArms do close () done;
          if Stack.length levels > 1 && not declaration && next <> ELSE && next <> THEN && next <> RBRACE then emit NEWLINE
        end
      end else if next = LET then Stack.push (column, InlineLet) levels;
      (match next with
         | _ when declaration && not fresh_line && next <> END -> fail first "expected an aligned declaration"
         | SIG when !previous = None -> ()
         | _ when fresh_line && not continuation && Stack.length levels = 1 && not declaration
          && next <> ELSE && next <> THEN && next <> RBRACE ->
           fail first "expected an indented block"
       | _ -> ())
    end;
    (match next with
     | DEF | AND -> function_header := true
     | EQUAL -> function_header := false
     | _ -> ());
    after_with := next = WITH;
    after_concat := next = CONCAT;
    accepts_args := (match next with NAME _ | RETURN | QNAME _ | TAG _ | PATH _ | QUALIFIED _ -> true | _ -> false);
    previous := Some last.pos_lnum;
    Queue.add (next, first, last) pending
  in
  fun buffer ->
    if Queue.is_empty pending then fill ();
    let symbol, first, last = Queue.take pending in
    buffer.Lexing.lex_start_p <- first;
    buffer.Lexing.lex_curr_p <- last;
    symbol