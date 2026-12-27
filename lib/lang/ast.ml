include Core

type specification =
  | Value of string * string list * ty
  | Abstract of string * string list * binder list
  | Manifest of data_decl
  | Submodule of string * signature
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
  | Definition of group
  | Module of string * module_expr
  | Signature of string * signature

type library = item list
type program = { items : item list; result : ty; main : expr }