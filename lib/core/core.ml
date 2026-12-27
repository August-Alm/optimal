type relevance = Relevant | Erased [@@deriving yojson]
type index =
  | Variable of string
  | Constructor of string * index list
[@@deriving yojson]

type ty =
  | Int
  | Bool
  | Unit
  | Param of string
  | Arr of ty * ty
  | Data of string * ty list
  | Indexed of string * ty list * index list
  | Pi of relevance * string * ty * ty
[@@deriving yojson]

let primitive = function
  | "int" -> Some Int
  | "bool" -> Some Bool
  | "unit" -> Some Unit
  | _ -> None

type tag = string option * string
type binder = string * ty [@@deriving yojson]
type data_decl = {
  family : string;
  params : string list;
  indices : binder list;
  constructors : (string * ty list) list;
  rules : (string * (binder list * ty)) list;
} [@@deriving yojson]

type 'ann term =
  | Literal of Primitive.literal
  | Binary of Primitive.op * 'ann term * 'ann term
  | If of 'ann term * 'ann term * 'ann term
  | Name of string * ty list
  | Lam of string * ty * 'ann term
  | Ghost of string * ty * 'ann term
  | App of 'ann term * 'ann term
  | Inst of 'ann term * index
  | Bind of string * 'ann * 'ann term * 'ann term
  | Con of tag * ty list * index list * 'ann term list
  | Match of string option * 'ann term * 'ann * 'ann arm list
  | Impossible
and 'ann arm = tag * string list * string list * 'ann term

type 'ann member = { name : string; signature : ty; body : 'ann term }
type 'ann definitions = { params : string list; members : 'ann member list }

type expr = ty option term
type group = ty option definitions
type checked_expr = ty term
type checked_group = ty definitions