type relevance = Relevant | Erased [@@deriving yojson]
type index =
  | Variable of string
  | Constructor of string * index list
[@@deriving yojson]

type ty =
  | Int
  | Bool
  | Unit
  | String
  | Param of string
  | Arr of ty * ty
  | Product of ty list
  | Data of string * ty list
  | Indexed of string * ty list * index list
  | Pi of relevance * string * ty * ty
[@@deriving yojson]

let primitive = function
  | "int" -> Some Int
  | "bool" -> Some Bool
  | "unit" -> Some Unit
  | "string" -> Some String
  | _ -> None

let scalar = function Operators.String -> String | Int | Ignored -> Int

type tag = string option * string
type binder = string * ty [@@deriving yojson]
type data_decl = {
  family : string;
  params : string list;
  indices : binder list;
  labels : string list;
  constructors : (string * ty) list;
} [@@deriving yojson]

let record_decl family params fields =
  let labels, domains = List.split fields in
  let result = Data (family, List.map (fun name -> Param name) params) in
  let signature = List.fold_right (fun domain rest -> Arr (domain, rest)) domains result in
  { family; params; indices = []; labels; constructors = ["$record", signature] }

let constructor_parts signature =
  let rec domains locals fields = function
    | Pi (Erased, name, sort, rest) when fields = [] ->
        domains ((name, sort) :: locals) fields rest
    | Arr (domain, rest) -> domains locals (domain :: fields) rest
    | result -> List.rev locals, List.rev fields, result
  in
  domains [] [] signature

type 'ann term =
  | Literal of Primitive.literal
  | Binary of Primitive.op * 'ann term * 'ann term
  | If of 'ann term * 'ann term * 'ann term
  | Name of string * ty list
  | Lam of string * ty * 'ann term
  | Lambda of string * 'ann term
  | Do of string * 'ann term
  | Ghost of string * ty * 'ann term
  | App of 'ann term * 'ann term
  | Inst of 'ann term * index
  | Bind of string * 'ann * 'ann term * 'ann term
  | Tuple of 'ann * 'ann term list
  | Record of string list option * (string * 'ann term) list
  | Project of string list option * 'ann term * string
  | Unpack of string list * 'ann term * 'ann * 'ann term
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