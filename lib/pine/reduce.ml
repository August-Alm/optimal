open Pine

let port_of_literal : Primitive.literal -> port = function
  | Int value | Float value -> Num value
  | Bool value -> Num (Bool.to_int value)
  | Unit -> Num 0
  | String bytes -> Buf bytes

let primitive op left right =
  let operation : Primitive.op = match op with
    | Add -> Add | Sub -> Sub | Mul -> Mul | Div -> Div | Rem -> Rem
    | Eq -> Eq | Lt -> Lt | Swi | Push | Call | FloatResult | Native _ -> assert false in
  port_of_literal (Primitive.eval operation (Int left) (Int right))

let relocate number = function
  | Slot index -> Slot (2 * number (index / 2) + index mod 2)
  | Lam node -> Lam (number node)
  | App node -> App (number node)
  | Pair node -> Pair (number node)
  | Select node -> Select (number node)
  | Tagged (tag, node) -> Tagged (tag, number node)
  | Case (count, node) -> Case (count, number node)
  | Opr (op, node) -> Opr (op, number node)
  | Dup (label, node) -> Dup (label, number node)
  | Sup (label, node) -> Sup (label, number node)
  | other -> other

let connected root slots removed pairs =
  let node = function
    | Slot index -> Some (index / 2)
    | Lam index | App index | Pair index | Select index
    | Tagged (_, index) | Case (_, index)
    | Opr (_, index) | Dup (_, index) | Sup (_, index) -> Some index
    | _ -> None in
  let edges = Array.make (Dynarray.length removed) [] in
  let connect left right = match node left, node right with
    | Some source, Some target ->
        edges.(source) <- target :: edges.(source);
        edges.(target) <- source :: edges.(target)
    | _ -> () in
  Dynarray.iteri (fun index port ->
    if not (Dynarray.get removed (index / 2)) then connect (Slot index) port) slots;
  List.iter (fun (left, right) -> connect left right) pairs;
  let seen = Array.make (Array.length edges) false and queue = Queue.create () in
  let visit index = if not seen.(index) then begin seen.(index) <- true; Queue.add index queue end in
  Option.iter visit (node root);
  while not (Queue.is_empty queue) do List.iter visit edges.(Queue.take queue) done;
  Array.iteri (fun index live -> if not live then Dynarray.set removed index true) seen;
  let live port = Option.fold ~none:false ~some:(Array.get seen) (node port) in
  List.filter (fun (left, right) -> live left || live right) pairs

let definition ?(expand = fun _ _ -> None) ?(commutations = 0) ?(on_switch = Fun.id) graph =
  let bytes_left = ref 65536 in
  let literal kind = function
    | Num bits when kind = Operators.Float -> Primitive.Float bits
    | Num value -> Primitive.Int value
    | Buf bytes -> String bytes
    | _ -> assert false in
  let size = function Buf bytes -> String.length bytes | _ -> 0 in
  let slots = Dynarray.of_array graph.slots in
  let removed = Dynarray.make (Array.length graph.slots / 2) false in
  let pending = Queue.of_seq (List.to_seq graph.redexes) in
  let first node = Dynarray.get slots (2 * node) in
  let second node = Dynarray.get slots (2 * node + 1) in
  let remove node = Dynarray.set removed node true in
  let discarded = Stack.create () in
  let copy body =
    let offset = Dynarray.length removed in
    let port = relocate (fun node -> offset + node) in
    Array.iter (fun value -> Dynarray.add_last slots (port value)) body.slots;
    for _node = 1 to Array.length body.slots / 2 do Dynarray.add_last removed false done;
    List.iter (fun (left, right) -> Queue.add (port left, port right) pending) body.redexes;
    port body.root in
  let wire left right =
    let connect index port =
      Dynarray.set slots index port;
      if port = Era && index mod 2 = 1 then Stack.push (index / 2) discarded in
    match left, right with
    | Slot index, Slot peer -> connect index right; connect peer left
    | Slot index, other | other, Slot index -> connect index other
    | _ -> Queue.add (left, right) pending in
  let annihilate left right =
    wire (first left) (first right);
    wire (second left) (second right);
    remove left; remove right in
  let distribute node value =
    wire (first node) value;
    wire (second node) value;
    remove node in
  let erase_calls () =
    if not (Stack.is_empty discarded) then begin
      let parents = Array.make (Dynarray.length removed) (-1) in
      Dynarray.iteri (fun index port -> match port with
        | App node when not (Dynarray.get removed (index / 2)) -> parents.(node) <- index
        | _ -> ()) slots;
      while not (Stack.is_empty discarded) do
        let node = Stack.pop discarded in
        let parent = parents.(node) in
          if parent >= 0 && not (Dynarray.get removed node) && second node = Era &&
           Dynarray.get slots parent = App node then begin
          remove node;
          wire (Slot parent) Era;
          wire (first node) Era
        end
      done
    end in
  let fuel = ref commutations in
  let commute left right =
    decr fuel;
    let index = function
      | Lam node | App node | Pair node | Select node | Opr (_, node)
      | Tagged (_, node) | Case (_, node)
      | Dup (_, node) | Sup (_, node) -> node | _ -> assert false in
    let row = index left and column = index right in
    let base = Dynarray.length removed in
    let slot offset = Slot (2 * base + offset) in
    for _node = 1 to 4 do Dynarray.add_last removed false done;
    List.iter (fun offset -> Dynarray.add_last slots (slot offset)) [4; 6; 5; 7; 0; 2; 1; 3];
    let copy = base + 1 in
    let fans label = function
      | Lam _ -> Sup (label, base + 2), Dup (label, base + 3)
      | App _ | Opr _ | Case _ -> Dup (label, base + 2), Sup (label, base + 3)
      | Pair _ | Tagged _ | Sup _ -> Dup (label, base + 2), Dup (label, base + 3)
      | Select _ | Dup _ -> Sup (label, base + 2), Sup (label, base + 3)
      | _ -> assert false in
    let first_fan, second_fan = match left with
      | Dup (label, _) | Sup (label, _) -> fans label right
      | _ -> assert false in
    wire (relocate (fun _ -> base) right) (first row);
    wire (relocate (fun _ -> copy) right) (second row);
    wire first_fan (first column);
    wire second_fan (second column);
    remove row; remove column in
  let residual = ref [] and blocked = ref [] in
  let rec choose count tag port =
    if count = 1 then Some port else match port with
    | Pair node ->
        let left = count / 2 in
        let selected, unused = if tag < left then
          choose left tag (first node), second
        else choose (count - left) (tag - left) (second node), first in
        Option.iter (fun _ -> wire (unused node) Era; remove node) selected;
        selected
    | _ -> None in
  let rec drain () =
    let changed = ref false in
    while not (Queue.is_empty pending) do
      let pair = Queue.take pending in
      match pair with
      | Ref key, App node | App node, Ref key ->
          if first node = Era && second node = Era then remove node
          else (match expand key node with
            | None -> blocked := pair :: !blocked
        | Some body -> wire (copy body) (App node); changed := true)
      | Lam left, App right | App right, Lam left
      | Pair left, Select right | Select right, Pair left -> annihilate left right; changed := true
      | (Case (count, node), ((Pair _ | Tagged _) as value)
        | ((Pair _ | Tagged _) as value), Case (count, node)) ->
          let tag, payload = match value with
            | Pair index -> 0, index
            | Tagged (tag, index) -> tag - 1, index
            | _ -> assert false in
          (match choose count tag (first node) with
           | None -> blocked := pair :: !blocked
           | Some handler ->
               on_switch ();
               wire (Slot (2 * node)) (Pair payload);
               wire (App node) handler;
               changed := true)
      | (Dup (label, left), Sup (other, right) | Sup (other, right), Dup (label, left)) when label = other ->
          annihilate left right; changed := true
      | (Dup _ as fan), ((Lam _ | Pair _ | Tagged _ | Sup _) as agent)
      | ((Lam _ | Pair _ | Tagged _ | Sup _) as agent), (Dup _ as fan)
      | (Sup _ as fan), ((App _ | Case _ | Select _ | Opr _) as agent)
      | ((App _ | Case _ | Select _ | Opr _) as agent), (Sup _ as fan) when !fuel > 0 ->
          commute fan agent; changed := true
      | (Tagged (_, node) | Case (_, node)), Era | Era, (Tagged (_, node) | Case (_, node))
      | (Lam node | App node | Pair node | Select node | Dup (_, node) | Sup (_, node) | Opr (_, node)), Era
      | Era, (Lam node | App node | Pair node | Select node | Dup (_, node) | Sup (_, node) | Opr (_, node)) -> distribute node Era; changed := true
      | Dup (_, node), ((Num _ | Buf _) as value) | ((Num _ | Buf _) as value), Dup (_, node) ->
          distribute node value; changed := true
      | Era, (Era | Num _ | Buf _ | Ref _) | (Num _ | Buf _ | Ref _), Era -> ()
      | Opr (FloatResult, _), Num _ | Num _, Opr (FloatResult, _) -> residual := pair :: !residual
      | Opr (Native name, node), ((Num _ | Buf _) as left)
      | ((Num _ | Buf _) as left), Opr (Native name, node) ->
          (match first node with
           | (Num _ | Buf _) as right ->
               let cost = 1 + size left + size right in
               let result = if cost > !bytes_left then None else
                 Option.bind (Operators.find_opt name) (fun op ->
                   Primitive.native name (literal op.left left) (literal op.right right)) in
               (match result with
                | None -> residual := pair :: !residual
                | Some value ->
                    bytes_left := !bytes_left - cost;
                    wire (second node) (port_of_literal value);
                    remove node; changed := true)
           | _ -> blocked := pair :: !blocked)
      | Opr (op, node), Num left | Num left, Opr (op, node) ->
          (match op, first node with
           | Swi, Pair branches ->
               on_switch ();
               let selected = if left = 0 then first else second in
               let unused = if left = 0 then second else first in
               wire (selected branches) (second node);
               wire (unused branches) Era;
               remove branches; remove node; changed := true
           | (Push | Call), _ -> residual := pair :: !residual
           | Swi, _ -> blocked := pair :: !blocked
           | _, Num right ->
               wire (second node) (primitive op left right);
               remove node; changed := true
           | _ -> blocked := pair :: !blocked)
      | _ -> residual := pair :: !residual
    done;
    erase_calls ();
    if not (Queue.is_empty pending) || (!changed && !blocked <> []) then begin
      List.iter (fun pair -> Queue.add pair pending) (List.rev !blocked);
      blocked := [];
      drain ()
    end in
  drain ();
  let pairs = connected graph.root slots removed (!blocked @ !residual) in
  let count = ref 0 in
  let numbers = Dynarray.to_array removed |> Array.map (fun dead ->
    if dead then -1 else begin incr count; !count - 1 end) in
  let port = relocate (fun node -> let index = numbers.(node) in assert (index >= 0); index) in
  let compact = Array.make (2 * !count) Era in
  Array.iteri (fun node index -> if index >= 0 then begin
    compact.(2 * index) <- port (first node);
    compact.(2 * index + 1) <- port (second node)
  end) numbers;
  let redexes = List.rev_map (fun (left, right) -> port left, port right) pairs in
  { root = port graph.root; slots = compact; redexes }