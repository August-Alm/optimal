module Ast = Ast
exception Error = Lexer.Error

let parse_input input =
  let buffer = Lexing.from_string "" in
  try Parser.program (Lexer.supplier input) buffer with
  | Parser.Error -> Lexer.fail buffer.lex_start_p "syntax error"

let parse text = parse_input (Sedlexing.Utf8.from_string text)