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

let demand_hints (image : image) =
  let proven = Array.make (Array.length image) Unknown in
  let analyze graph =
    let slots = graph.slots in
    let first node = slots.(2 * node) and second node = slots.(2 * node + 1) in
    match graph.root with
    | Lam root when first root = Era ->
        (match second root with
        | Lam left ->
              let principal = Array.make (Array.length slots / 2) (Era, Era) in
              let index port peer = match port with
                | App node | Opr (_, node) -> principal.(node) <- port, peer
                | _ -> () in
              Array.iteri (fun slot port -> index port (Slot slot)) slots;
              List.iter (fun (a, b) -> index a b; index b a) graph.redexes;
              let inputs = Array.make (Array.length slots) 0 in
              let rec bind mask slot = match slots.(slot) with
                | Dup (_, node) when inputs.(slot) = 0 ->
                    inputs.(slot) <- mask;
                    bind mask (2 * node); bind mask (2 * node + 1)
                | _ -> inputs.(slot) <- mask in
              bind 1 (2 * left);
              let seen = Array.make (Array.length principal) false in
              let rec demand scalar = function
                | Slot slot when inputs.(slot) <> 0 -> if scalar then inputs.(slot) else 0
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
                    | App _, Slot inner when inner mod 2 = 1 ->
                        (match principal.(inner / 2) with
                        | App _, Ref key when first (inner / 2) = Era && proven.(key) = Strict_one ->
                          demand true (first node)
                        | App _, Slot wrapper when wrapper mod 2 = 1 ->
                            (match principal.(wrapper / 2) with
                          | App _, Ref key when first (wrapper / 2) = Era && proven.(key) = Strict_pair ->
                                demand true (first (inner / 2)) lor demand true (first node)
                            | _ -> 0)
                        | _ -> 0)
                    | _ -> 0)
                | _ -> 0 in
                (match second left with
                | Lam right ->
                  bind 2 (2 * right);
                  if demand false (second right) = 3 then Strict_pair else Unknown
                | body -> if demand false body = 1 then Strict_one else Unknown)
            | _ -> Unknown)
          | _ -> Unknown in
  let changed = ref true in
  while !changed do
    changed := false;
    Array.iteri (fun key graph ->
      if key <> 0 && proven.(key) = Unknown then begin
        let hint = analyze graph in
        if hint <> Unknown then (proven.(key) <- hint; changed := true)
      end) image
  done;
  proven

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
  let strict = demand_hints image in
  Array.iteri (fun key definition ->
    let port value = word (encode ?opcode buffers value) in
    count (Array.length definition.slots / 2);
    count (List.length definition.redexes);
    port definition.root;
    (match definition.root with
    | Lam root when strict.(key) <> Unknown ->
      let hint = if strict.(key) = Strict_pair then 17L else 33L in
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