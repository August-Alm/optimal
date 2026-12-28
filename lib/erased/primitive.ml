type literal = Int of int | Float of int | Bool of bool | Unit | String of string
type op = Add | Sub | Mul | Div | Rem | Eq | Ne | Lt | Le | Gt | Ge | Native of string

let float_bits value = Int64.(to_int (shift_right (bits_of_float value) 4))
let float_value bits = Int64.(float_of_bits (shift_left (of_int bits) 4))
let floating value = Float (float_bits value)

let float_op = function
  | Add -> "FADD" | Sub -> "FSUB" | Mul -> "FMUL" | Div -> "FDIV" | Rem -> "FREM"
  | Eq -> "FEQ" | Ne -> "FNE" | Lt -> "FLT" | Le -> "FLE" | Gt -> "FGT" | Ge -> "FGE"
  | Native _ -> invalid_arg "float_op"

let native name left right = match name, left, right with
  | "ITOF", Int number, _ -> Some (floating (float_of_int number))
  | _, Float bits, Float other ->
    let left = float_value bits and right = float_value other in
    (match name with
     | "FADD" -> Some (floating (left +. right))
     | "FSUB" -> Some (floating (left -. right))
     | "FMUL" -> Some (floating (left *. right))
     | "FDIV" -> Some (floating (left /. right))
     | "FREM" -> Some (floating (mod_float left right))
     | "FEQ" -> Some (Bool (left = right))
     | "FNE" -> Some (Bool (left <> right))
     | "FLT" -> Some (Bool (left < right))
     | "FLE" -> Some (Bool (left <= right))
     | "FGT" -> Some (Bool (left > right))
     | "FGE" -> Some (Bool (left >= right))
     | "FPOWN" -> Some (floating (left ** right))
     | _ -> None)
  | _, Float bits, Int power ->
    let value = float_value bits in
    (match name with
     | "FTOI" -> Some (Int (if value >= -.0x1p59 && value < 0x1p59 then int_of_float value else 0))
     | "FPOW" ->
       let magnitude = abs_float value ** float_of_int power in
       Some (floating (if Float.sign_bit value && power land 1 = 1 then -.magnitude else magnitude))
     | "FEXP" -> Some (floating (exp value))
     | "FLOG" -> Some (floating (log value))
     | "FFLOOR" -> Some (floating (floor value))
     | "FCEIL" -> Some (floating (ceil value))
     | "FROUND" -> Some (floating (Float.round value))
     | _ -> None)
  | "LEN", String bytes, _ -> Some (Int (String.length bytes))
  | "GET", String bytes, Int index ->
      Some (Int (if index < 0 || index >= String.length bytes then 0 else Char.code bytes.[index]))
  | "CAT", String left, String right -> Some (String (left ^ right))
  | "BYTE", Int byte, _ -> Some (String (String.make 1 (Char.chr (byte land 255))))
  | "STRCMP", String left, String right -> Some (Int (Int.compare (String.compare left right) 0))
  | ("TAKE" | "DROP"), String bytes, Int count ->
      let length = String.length bytes in
      let split = max 0 (min length count) in
      Some (String (if name = "TAKE" then String.sub bytes 0 split
                    else String.sub bytes split (length - split)))
  | _ -> None

let wrap value = (value lsl 3) asr 3

let check value =
  if wrap value <> value then raise (Types.Error "integer outside signed 60-bit range")

let eval op left right = match op, left, right with
  | Native name, _, _ -> (match native name left right with
      | Some result -> result | None -> raise (Types.Error ("cannot evaluate external " ^ name)))
  | Eq, Int left, Int right -> Bool (left = right)
  | Ne, Int left, Int right -> Bool (left <> right)
  | Eq, Bool left, Bool right -> Bool (left = right)
  | Ne, Bool left, Bool right -> Bool (left <> right)
  | Add, Int left, Int right -> Int (wrap (left + right))
  | Sub, Int left, Int right -> Int (wrap (left - right))
  | Mul, Int left, Int right -> Int (wrap (left * right))
  | Div, Int left, Int right -> Int (if right = 0 then 0 else wrap (left / right))
  | Rem, Int left, Int right -> Int (if right = 0 then 0 else left mod right)
  | Lt, Int left, Int right -> Bool (left < right)
  | Le, Int left, Int right -> Bool (left <= right)
  | Gt, Int left, Int right -> Bool (left > right)
  | Ge, Int left, Int right -> Bool (left >= right)
  | _ -> raise (Types.Error "invalid primitive operands")