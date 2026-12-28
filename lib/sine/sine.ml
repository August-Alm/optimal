type operator =
    Add | Sub | Mul | Div | Rem | Eq | Lt | Swi | Push | Call | FloatResult | Native of string
  [@@deriving yojson]

type data = string

let data_to_yojson bytes =
  let digits = "0123456789abcdef" in
  `String (String.init (2 * String.length bytes) (fun index ->
    let byte = Char.code bytes.[index / 2] in
    digits.[if index mod 2 = 0 then byte lsr 4 else byte land 15]))

let data_of_yojson = function
  | `String hex when String.length hex mod 2 = 0 ->
      let digit = function
        | '0' .. '9' as ch -> Char.code ch - Char.code '0'
        | 'a' .. 'f' as ch -> Char.code ch - Char.code 'a' + 10
        | _ -> raise Exit in
      (try Ok (String.init (String.length hex / 2) (fun index ->
         Char.chr (digit hex.[2 * index] * 16 + digit hex.[2 * index + 1])))
       with Exit -> Error "invalid buffer")
  | _ -> Error "invalid buffer"

type port =
    Slot of int
  | Era | Con of int | Dup of int * int
  | Num of int | Buf of data | Ref of int | Opr of operator * int
[@@deriving yojson]

type definition =
  { root : port; slots : port array; redexes : (port * port) list }
[@@deriving yojson]

type image = definition array

let encode ?(opcode = fun name -> (Operators.find name).code) buffers port =
  let pack value shift tag =
    Int64.(logor (shift_left (of_int value) shift) tag)
  in
  match port with
  | Slot index -> pack index 16 0L
  | Era -> 1L
  | Num value -> pack value 4 2L
  | Buf bytes -> pack (Hashtbl.find buffers bytes) 4 3L
  | Opr (op, node) ->
      let code = match op with
        | Add -> 0 | Sub -> 1 | Mul -> 2 | Div -> 3 | Rem -> 4
        | Eq -> 10 | Lt -> 11 | Swi -> 23
        | Push -> 24 | Call -> 25 | FloatResult -> 26
        | Native name -> opcode name
      in
      pack node 17 (Int64.of_int ((code lsl 4) lor 10))
  | Ref number -> pack number 4 5L
  | Con node -> pack node 17 8L
  | Dup (label, node) ->
      pack node 17 (Int64.of_int ((label lsl 4) lor 9))

let write ?opcode channel (image : image) =
  let buffer = Bytes.create 8 in
  let word value =
    Bytes.set_int64_ne buffer 0 value;
    output_bytes channel buffer
  in
  let count size = word (Int64.of_int size) in
  let buffers = Hashtbl.create 16 and ordered = Queue.create () in
  let collect = function
    | Buf bytes when not (Hashtbl.mem buffers bytes) ->
        Hashtbl.add buffers bytes (Queue.length ordered); Queue.add bytes ordered
    | _ -> () in
  Array.iter (fun definition ->
    collect definition.root;
    Array.iter collect definition.slots;
    List.iter (fun (left, right) -> collect left; collect right) definition.redexes) image;
  let port value = word (encode ?opcode buffers value) in
  count (Array.length image);
  count (Queue.length ordered);
  Queue.iter (fun bytes ->
    let size = String.length bytes in
    count size;
    output_string channel bytes;
    output_string channel (String.make ((-size) land 7) '\000')) ordered;
  Array.iter (fun definition ->
    count (Array.length definition.slots / 2);
    count (List.length definition.redexes);
    port definition.root;
    Array.iter port definition.slots;
    List.iter (fun (left, right) ->
      port left; port right
    ) definition.redexes
  ) image

let save filename image =
  Out_channel.with_open_bin filename (fun ch -> write ch image)

module Net = struct

  type t = {
    fresh_label : unit -> int;
    mutable nodes : int;
    mutable wires : (int * port) list;
    mutable pairs : (port * port) list
  }

  let create ~fresh_label =
    { fresh_label; nodes = 0; wires = []; pairs = [] }

  let wire net left right =
    let connect index port = net.wires <- (index, port) :: net.wires in
    match left, right with
    | Slot first, Slot second -> connect first right; connect second left
    | Slot index, port | port, Slot index -> connect index port
    | _ -> net.pairs <- (left, right) :: net.pairs

  let node net =
    let index = net.nodes in
    net.nodes <- index + 1;
    index, Slot (2 * index), Slot (2 * index + 1)

  let con net =
    let index, first, second = node net in
    Con index, first, second

  let rec distribute net source = function
    | [] -> wire net source Era
    | [target] -> wire net source target
    | target :: rest ->
        let index, left, right = node net in
        wire net source (Dup (net.fresh_label (), index));
        wire net left target;
        distribute net right rest

  let finish net root =
    let slots = Array.make (2 * net.nodes) Era in
    let filled = Array.make (Array.length slots) false in
    List.iter (fun (index, port) ->
      if filled.(index) then
        invalid_arg "Sine: slot connected twice";
      filled.(index) <- true;
      slots.(index) <- port) net.wires;
    if not (Array.for_all Fun.id filled) then
      invalid_arg "Sine: unconnected slot";
    { root; slots; redexes = List.rev net.pairs }
end