module Ast = Ast
exception Error = Lexer.Error

let parse_with entry input =
  let buffer = Lexing.from_string "" in
  try entry (Lexer.supplier input) buffer with
  | Parser.Error -> Lexer.fail buffer.lex_start_p "syntax error"
  | Sedlexing.MalFormed -> Lexer.fail buffer.lex_curr_p "invalid UTF-8 source"

let parse_input = parse_with Parser.program
let parse text = parse_input (Sedlexing.Utf8.from_string text)
let library text = parse_with Parser.library (Sedlexing.Utf8.from_string text)
let signature text = parse_with Parser.interface_file (Sedlexing.Utf8.from_string text)