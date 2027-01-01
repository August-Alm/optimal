open Pine

module Inputs = Set.Make (Int)

type summary = Inputs.t option
type kind = Constructor | Fan | Operands | Shared_cut | No_shared_fan

let both left right : summary = match left, right with
  | Some first, Some second -> Some (Inputs.union first second)
  | _ -> None

let analyze graph visit =
  let slots = graph.slots in
  let count = Array.length slots / 2 in
  let agents = Array.make count Era and peers = Array.make count Era in
  let index peer = function
    | (Pair node | Tagged (_, node) | Dup (_, node) | App node | Select node
      | Case (_, node) | Sup (_, node) | Opr (_, node)) as agent ->
        agents.(node) <- agent; peers.(node) <- peer
    | _ -> () in
  index Era graph.root;
  Array.iteri (fun slot -> index (Slot slot)) slots;
  List.iter (fun (left, right) -> index left right; index right left) graph.redexes;
  let args = Array.make count 0 in
  let rec parameters position = function
    | Lam node when args.(node) = 0 ->
        args.(node) <- position;
        parameters (position + 1) slots.(2 * node + 1)
    | _ -> () in
  (match graph.root with
  | Lam root when slots.(2 * root) = Era -> parameters 1 slots.(2 * root + 1)
  | _ -> ());
  let facts = Array.make count None and users = Array.make count [] in
  let queue = Queue.create () in
  let source = function
    | Pair node | Tagged (_, node) -> Some node
    | Slot slot ->
        let node = slot / 2 in
        (match agents.(node) with Dup _ -> Some node | _ -> None)
    | _ -> None in
  let read = function
    | Num _ -> Some Inputs.empty
    | Slot slot when slot mod 2 = 0 && args.(slot / 2) <> 0 -> Some (Inputs.singleton args.(slot / 2))
    | port -> Option.bind (source port) (Array.get facts) in
  Array.iteri (fun node agent ->
    let watch port =
      Option.iter (fun src -> users.(src) <- node :: users.(src)) (source port) in
    match agent with
    | Pair _ | Tagged _ -> watch slots.(2 * node); watch slots.(2 * node + 1); Queue.add node queue
    | Dup _ -> watch peers.(node); Queue.add node queue
    | _ -> ()) agents;
  while not (Queue.is_empty queue) do
    let node = Queue.take queue in
    if facts.(node) = None then begin
      facts.(node) <- (match agents.(node) with
        | Pair _ | Tagged _ -> both (read slots.(2 * node)) (read slots.(2 * node + 1))
        | Dup _ -> read peers.(node)
        | _ -> None);
      if Option.is_some facts.(node) then List.iter (fun user -> Queue.add user queue) users.(node)
    end
  done;
  let upstream boundary start =
    let seen = Array.make count false and fans = ref Inputs.empty in
    let rec walk node =
      if node <> boundary && not seen.(node) then begin
        seen.(node) <- true;
        match agents.(node) with
        | Dup _ -> fans := Inputs.add node !fans; follow peers.(node)
        | Select _ -> follow peers.(node)
        | App _ | Opr _ | Case _ -> follow peers.(node); follow slots.(2 * node)
        | Pair _ | Tagged _ | Sup _ -> follow slots.(2 * node); follow slots.(2 * node + 1)
        | _ -> ()
      end
    and follow = function
      | Slot slot -> walk (slot / 2)
      | Pair node | Tagged (_, node) | Sup (_, node) -> walk node
      | _ -> () in
    walk (start / 2);
    !fans in
  Array.iteri (fun node -> function
    | Pair _ | Tagged _ -> visit node Constructor facts.(node)
    | Dup _ -> visit node Fan facts.(node)
    | Opr ((Add | Sub | Mul | Div | Rem | Eq | Lt), _) ->
      let left = peers.(node) and right = slots.(2 * node) in
      visit node Operands (both (read left) (read right));
      (match left, right with
      | Slot first, Slot second ->
        let shared = Inputs.inter (upstream node first) (upstream node second) in
        if Inputs.is_empty shared then visit node No_shared_fan None
        else visit node Shared_cut (Inputs.fold (fun fan acc -> both acc facts.(fan))
          shared (Some Inputs.empty))
      | _ -> ())
    | _ -> ()) agents