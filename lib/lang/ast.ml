include Core

type alias = { key : string; parameters : string list; binders : binder list; target : string }
[@@deriving yojson]

type specification =
  | Value of string * string list * ty
  | Abstract of string * string list * binder list
  | Manifest of data_decl
  | Export_alias of alias
  | Export_module of string * string
  | Submodule of string * signature
  | Export_signature of string
and signature =
  | Named of string
  | Sig of specification list
  | Arrow of string * signature * signature
[@@deriving yojson]

type module_expr =
  | Path of string
  | Structure of item list
  | Functor of string * signature * module_expr
  | Apply of module_expr * string
  | Seal of module_expr * signature
and item =
  | Import of string
  | Open of string
  | Declaration of data_decl
  | Alias of alias
  | Definition of group
  | World of string * ty * string
  | Module of string * module_expr
  | Signature of string * signature

type library = item list
type program = { items : item list; result : ty; main : expr }

let world_operators : (string * (int * ty list * ty)) list = [
  "OPEN", (5, [String; Int], Int);
  "CLOSE", (6, [Int], Unit);
  "FLUSH", (7, [Int], Unit);
  "READ", (8, [Int; Int], String);
  "WRITE", (9, [Int; String], Int);
  "COLLECT", (10, [Int; Int], String);
  "ERROR_INFO", (11, [Int], String);
  "UNHANDLED", (12, [String], Unit);
  "GET_ARGS", (13, [], String);
]

let external_definition name signature operator : group =
  let op = Operators.find operator in
  let left = Name ("$left", []) in
  let call right = Binary (Native operator, left, right) in
  let body = match op.right with
    | Ignored -> call (Literal (Int 0))
    | right -> Lam ("$right", scalar right, call (Name ("$right", []))) in
  let body = Lam ("$left", scalar op.left, body) in
  { total = false; params = []; members = [{ name; signature; body }] }