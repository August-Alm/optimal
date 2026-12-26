type ty = Base | Param of string | Arr of ty * ty | Data of string * ty list
[@@deriving yojson]
type tag = string option * string
type data_decl = {
  family : string;
  params : string list;
  constructors : (string * ty list) list;
} [@@deriving yojson]

type expr =
  | Literal of Primitive.literal
  | Binary of Primitive.op * expr * expr
  | If of expr * expr * expr
  | Name of string * ty list
  | Lam of string * ty * expr
  | App of expr * expr
  | Bind of string * ty * expr * expr
  | Con of tag * ty list * expr list
  | Match of string option * expr * ty * arm list
and arm = tag * string list * expr

type definition = { name : string; signature : ty; body : expr }
type group = { params : string list; members : definition list }
type specification =
  | Value of string * string list * ty
  | Abstract of string * string list
  | Manifest of data_decl
  | Submodule of string * signature
and signature = Named of string | Sig of specification list | Arrow of string * signature * signature
[@@deriving yojson]

type module_expr = Path of string | Structure of item list | Functor of string * signature * module_expr
                 | Apply of module_expr * string | Seal of module_expr * signature
and item = Import of string | Open of string | Declaration of data_decl | Definition of group
         | Module of string * module_expr | Signature of string * signature

type library = item list
type program = { items : item list; result : ty; main : expr }