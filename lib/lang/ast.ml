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
type library = { declarations : data_decl list; definitions : group list }
type program = { decls : data_decl list; groups : group list; result : ty; main : expr }