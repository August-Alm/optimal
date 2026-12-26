open Parser

exception Error of Lexing.position * string

let fail pos message = raise (Error (pos, message))
let lower = [%sedlex.regexp? 'a'..'z' | '_']
let name = [%sedlex.regexp? lower, Star (lower | '0'..'9')]
let tag = [%sedlex.regexp? 'A'..'Z', Star (lower | 'A'..'Z' | '0'..'9')]

let keyword = function
  | "type" -> TYPE | "of" -> OF | "def" -> DEF | "and" -> AND
  | "main" -> MAIN | "base" -> BASE | "fun" -> FUN | "let" -> LET
  | "match" -> MATCH | "with" -> WITH
  | "true" -> TRUE | "false" -> FALSE
  | "if" -> IF | "then" -> THEN | "else" -> ELSE
  | text -> NAME text

let rec token input = match%sedlex input with
  | Plus (' ' | '\t' | '\r' | '\n') -> token input
  | Plus ('0'..'9') ->
      (match int_of_string_opt (Sedlexing.Utf8.lexeme input) with
       | Some value when value <= 1 lsl 59 -> NUMBER value
       | _ -> fail (fst (Sedlexing.lexing_positions input)) "integer outside signed 60-bit range")
  | name -> keyword (Sedlexing.Utf8.lexeme input)
  | '\'', name -> PARAM (Sedlexing.Utf8.lexeme input)
  | tag -> TAG (Sedlexing.Utf8.lexeme input)
  | name, '.', tag ->
      let text = Sedlexing.Utf8.lexeme input in
      let dot = String.index text '.' in
      QUALIFIED (String.sub text 0 dot, String.sub text (dot + 1) (String.length text - dot - 1))
  | "->" -> ARROW
  | '+' -> PLUS | '-' -> MINUS | '/' -> SLASH | '%' -> PERCENT
  | "<=" -> LE | ">=" -> GE | "<>" | "!=" -> NE | "==" -> EQUAL_EQUAL
  | '=' -> EQUAL | ':' -> COLON | '*' -> STAR | ',' -> COMMA
  | '(' -> LPAREN | ')' -> RPAREN | '[' -> LBRACKET | ']' -> RBRACKET
  | '<' -> LT | '>' -> GT | '|' -> BAR
  | eof -> EOF
  | _ -> fail (fst (Sedlexing.lexing_positions input)) "unexpected character"

let gap = [%sedlex.regexp? Star (' ' | '\t')]
let type_head = [%sedlex.regexp? gap, Star ('(', gap), Opt '\'', name, gap]

let starts_arguments input =
  let found = match%sedlex input with
    | type_head, Star (')', gap), ('>' | '<' | ',' | "->"),
      Star (name | '\'' | ' ' | '\t' | '(' | ')' | ',' | '<' | "->"), '>' -> true
    | type_head, Star (')', gap), '>' -> true
    | _ -> false
  in
  Sedlexing.rollback input;
  found

type level = Root | InlineLet | Block | AlignedArms

let supplier input =
  let pending = Queue.create () and levels = Stack.create () in
  let previous = ref None and after_with = ref false in
  let accepts_args = ref false in
  let fill () =
    let next = token input in
    let first, last = Sedlexing.lexing_positions input in
    let next = if next = LT && not (!accepts_args && starts_arguments input) then LESS else next in
    let column = first.pos_cnum - first.pos_bol in
    let emit symbol = Queue.add (symbol, first, first) pending in
    let close () =
      match snd (Stack.pop levels) with
      | Block | AlignedArms -> emit DEDENT
      | InlineLet | Root -> ()
    in
    let top () = fst (Stack.top levels) in
    let fresh_line = !previous <> Some first.pos_lnum in
    if next = EOF then begin
      while Stack.length levels > 1 do close () done
    end else begin
      if Stack.is_empty levels then Stack.push (column, Root) levels;
      if fresh_line then begin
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
          if Stack.length levels > 1 && next <> ELSE && next <> THEN then emit NEWLINE
        end
      end else if next = LET then Stack.push (column, InlineLet) levels;
      (match next with
       | TYPE | DEF | AND when not fresh_line || Stack.length levels <> 1 ->
           fail first "expected an aligned top-level declaration"
      | _ when fresh_line && Stack.length levels = 1 && next <> TYPE && next <> DEF && next <> AND
          && next <> ELSE && next <> THEN ->
           fail first "expected an indented block"
       | _ -> ())
    end;
    after_with := next = WITH;
    accepts_args := (match next with NAME _ | TAG _ | QUALIFIED _ -> true | _ -> false);
    previous := Some last.pos_lnum;
    Queue.add (next, first, last) pending
  in
  fun buffer ->
    if Queue.is_empty pending then fill ();
    let symbol, first, last = Queue.take pending in
    buffer.Lexing.lex_start_p <- first;
    buffer.Lexing.lex_curr_p <- last;
    symbol