type step =
  | Define of Ast.group
  | Parameter of Interface.value
  | World of Interface.value * string
  | Instantiate of { prefix : string; symbols : string -> string; families : string -> string }

type t = {
  mutable declarations : Ast.data_decl list;
  mutable steps : step list;
  mutable imports : string list;
}

let create () = { declarations = []; steps = []; imports = [] }
let add plan step = plan.steps <- step :: plan.steps
let declare plan decl = plan.declarations <- decl :: plan.declarations

let inside prefix key = String.starts_with ~prefix:(prefix ^ ".") key

let substitute prefix replacement fallback key =
  if key = prefix || inside prefix key then
    replacement ^ String.sub key (String.length prefix) (String.length key - String.length prefix)
  else fallback key