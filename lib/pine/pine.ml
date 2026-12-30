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
  | Era | Lam of int | App of int | Pair of int | Select of int
  | Tagged of int * int | Case of int * int
  | Dup of int * int | Sup of int * int
  | Num of int | Buf of data | Ref of int | Opr of operator * int
[@@deriving yojson]

type definition =
  { root : port; slots : port array; redexes : (port * port) list }
[@@deriving yojson]

type image = definition array

type demand_hint = Unknown | Strict_one | Strict_pair

type demand = { arity : int; strict : int; numeric : int }

let demands (image : image) =
  let inputs graph =
    let rec collect acc = function
      | Lam node when List.length acc < 16 -> collect (node :: acc) graph.slots.(2 * node + 1)
      | body -> List.rev acc, body in
    match graph.root with
    | Lam root when graph.slots.(2 * root) = Era -> collect [] graph.slots.(2 * root + 1)
    | _ -> [], Era in
  let bodies = Array.map inputs image in
  let proven = Array.map (fun (args, _) ->
    let arity = List.length args in
    { arity; strict = (1 lsl arity) - 1; numeric = 0 }) bodies in
  let analyze key graph =
    let slots = graph.slots in
    let first node = slots.(2 * node) and second node = slots.(2 * node + 1) in
    let args, body = bodies.(key) in
    let principal = Array.make (Array.length slots / 2) (Era, Era) in
    let index port peer = match port with
      | App node | Opr (_, node) -> principal.(node) <- port, peer
      | _ -> () in
    Array.iteri (fun slot port -> index port (Slot slot)) slots;
    List.iter (fun (left, right) -> index left right; index right left) graph.redexes;
    let variables = Array.make (Array.length slots) 0 in
    let rec bind mask slot = match slots.(slot) with
      | Dup (_, node) when variables.(slot) = 0 ->
          variables.(slot) <- mask;
          bind mask (2 * node); bind mask (2 * node + 1)
      | _ -> variables.(slot) <- mask in
    List.iteri (fun pos node -> bind (1 lsl pos) (2 * node)) args;
    let seen = Array.make (Array.length principal) false and numeric = ref 0 in
    let rec demand scalar = function
      | Slot slot when variables.(slot) <> 0 ->
          if scalar then numeric := !numeric lor variables.(slot);
          variables.(slot)
      | Slot slot when slot mod 2 = 1 && not seen.(slot / 2) ->
          let node = slot / 2 in
          seen.(node) <- true;
          (match principal.(node) with
          | Opr ((Add | Sub | Mul | Div | Rem | Eq | Lt), _), arg ->
              demand true arg lor demand true (first node)
          | Opr (Swi, _), test ->
              let branches = match first node with
                | Pair pair -> demand scalar (first pair) land demand scalar (second pair)
                | _ -> 0 in
              demand true test lor branches
          | App _, fn -> call [first node] fn
          | _ -> 0)
      | _ -> 0
    and call actuals = function
      | Slot slot when slot mod 2 = 1 && List.length actuals <= 16 ->
          let node = slot / 2 in
          (match principal.(node) with
          | App _, Ref target when first node = Era && target >= 0 && target < Array.length proven ->
              let summary = proven.(target) in
              if List.length actuals <> summary.arity then 0 else
              List.fold_right (fun arg (bit, mask) ->
                let uses = if summary.strict land bit = 0 then 0
                  else demand (summary.numeric land bit <> 0) arg in
                bit lsr 1, mask lor uses) actuals (1 lsl (summary.arity - 1), 0) |> snd
          | App _, fn -> call (first node :: actuals) fn
          | _ -> 0)
      | _ -> 0 in
    let strict = demand false body in
    { arity = List.length args; strict; numeric = !numeric land strict } in
  let rec solve numbers =
    let changed = ref false in
    Array.iteri (fun key graph ->
      let old = proven.(key) in
      if old.arity > 0 then begin
        let next = analyze key graph in
        let next = if numbers then next else { next with numeric = 0 } in
        if old <> next then (proven.(key) <- next; changed := true)
      end) image;
    if !changed then solve numbers in
  solve false;
  solve true;
  proven

let demand_hints image =
  Array.mapi (fun key summary -> match key, summary.arity, summary.numeric with
    | 0, _, _ -> Unknown
    | _, 1, 1 -> Strict_one
    | _, 2, 3 -> Strict_pair
    | _ -> Unknown) (demands image)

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
  | Lam node -> pack node 17 8L
  | App node -> pack node 17 11L
  | Pair node -> pack node 17 13L
  | Select node -> pack node 17 14L
  | Tagged (tag, node) -> pack node 17 (Int64.of_int ((tag lsl 4) lor 13))
  | Case (count, node) -> pack node 17 (Int64.of_int ((count lsl 4) lor 15))
  | Dup (label, node) -> pack node 17 (Int64.of_int ((label lsl 4) lor 9))
  | Sup (label, node) -> pack node 17 (Int64.of_int ((label lsl 4) lor 12))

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
  count (Array.length image);
  count (Queue.length ordered);
  Queue.iter (fun bytes ->
    let size = String.length bytes in
    count size;
    output_string channel bytes;
    output_string channel (String.make ((-size) land 7) '\000')) ordered;
  let strict = demands image in
  Array.iteri (fun key definition ->
    let port value = word (encode ?opcode buffers value) in
    count (Array.length definition.slots / 2);
    count (List.length definition.redexes);
    port definition.root;
    (match definition.root with
    | Lam root when key <> 0 && strict.(key).numeric <> 0 ->
      let hint = match strict.(key) with
        | { arity = 1; _ } -> 33L
        | { arity = 2; numeric = 3; _ } -> 17L
        | info -> Int64.of_int ((info.numeric lsl 8) lor 65) in
      Array.iteri (fun slot value -> if slot = 2 * root then word hint else port value) definition.slots
    | _ -> Array.iter port definition.slots);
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

  let agent make net =
    let index, first, second = node net in
    make index, first, second

  let lam = agent (fun node -> Lam node)
  let app = agent (fun node -> App node)
  let pair = agent (fun node -> Pair node)
  let select = agent (fun node -> Select node)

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
        invalid_arg "Pine: slot connected twice";
      filled.(index) <- true;
      slots.(index) <- port) net.wires;
    if not (Array.for_all Fun.id filled) then
      invalid_arg "Pine: unconnected slot";
    { root; slots; redexes = List.rev net.pairs }
end