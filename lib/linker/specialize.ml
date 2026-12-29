open Pine

type adapter = Direct | Ignore_second
type parameter = { position : int; fans : int list; calls : port list; adapter : adapter }

let references (template : Template.t) =
  List.filter_map (function
    | Ref index, Con node -> Some (template.dependencies.(index), node)
    | _ -> None) template.graph.redexes

let rec argument slots node position =
  match slots.(2 * node + 1) with
  | Con next -> if position = 0 then Some next else argument slots next (position - 1)
  | _ -> None

let ignored_argument slots outer =
  match slots.(2 * outer), slots.(2 * outer + 1) with
  | Slot arg, Con inner when arg mod 2 = 0 && slots.(2 * inner) = Era &&
      slots.(2 * inner + 1) = Slot (arg + 1) -> Some (inner, arg / 2)
  | _ -> None

let parameters target (template : Template.t) =
  let slots = template.graph.slots in
  let refs = references template in
  let recursive = refs |> List.filter_map (fun (key, node) ->
    if key = target then Some node else None) in
  let rec forwards call node = match slots.(2 * node + 1) with
    | Con input ->
        call = Slot (2 * input) ||
        (match slots.(2 * input) with
        | Con outer -> Option.fold ~none:false ~some:(fun (_, apply) -> call = Con apply)
            (ignored_argument slots outer)
        | _ -> false) || forwards call input
    | _ -> false in
  let inspect root position callback =
    if not callback then None else
    let binder = Option.get (argument slots root position) in
    let forwarded = List.filter_map (fun node -> argument slots node position) recursive in
    if List.length forwarded <> List.length recursive then None else
    let fans = ref [] and calls = ref [] and inputs = ref [] in
    let rec visit = function
      | Dup (_, node) ->
          fans := node :: !fans;
          visit slots.(2 * node) && visit slots.(2 * node + 1)
      | Con _ as call -> calls := call :: !calls; true
      | Slot index when index mod 2 = 0 -> inputs := index / 2 :: !inputs; true
      | _ -> false in
    if recursive = [] then
        match refs, slots.(2 * binder) with
        | [_, wrapper], call when forwards call wrapper ->
          Some { position; fans = []; calls = [call]; adapter = Direct }
      | _ -> None
    else if visit slots.(2 * binder) && !calls <> [] &&
       List.sort compare !inputs = List.sort compare forwarded then
      Some { position; fans = !fans; calls = List.rev !calls; adapter = Direct }
    else None
  in
  match template.graph.root with
  | Con root when recursive <> [] || List.length refs = 1 ->
      List.mapi (inspect root) template.parameters |> List.filter_map Fun.id
  | _ -> []

let compact ?(relabel = true) graph removed =
  let count = ref 0 and fans = ref 0 in
  let numbers = Array.map (fun drop -> if drop then -1 else begin incr count; !count - 1 end) removed in
  let number node = let index = numbers.(node) in assert (index >= 0); index in
  let port = function
    | Slot index -> Slot (2 * number (index / 2) + index mod 2)
    | Con node -> Con (number node)
    | Opr (op, node) -> Opr (op, number node)
    | Dup (label, node) -> incr fans; Dup ((if relabel then !fans - 1 else label), number node)
    | other -> other in
  let slots = Array.make (2 * !count) Era in
  Array.iteri (fun index value ->
    if not removed.(index / 2) then slots.(2 * number (index / 2) + index mod 2) <- port value) graph.slots;
  let redexes = List.map (fun (left, right) -> port left, port right) graph.redexes in
  let root = port graph.root in
  { root; slots; redexes }, !fans

let instantiate ~choose ~owner bindings (template : Template.t) =
  let graph = template.graph in
  let refs = references template in
  let named = Hashtbl.create 8 in
  List.iter (fun (key, node) -> match graph.slots.(2 * node + 1) with
    | Slot index when index mod 2 = 0 -> Hashtbl.add named (Slot index) (key, [node])
    | Con _ as call -> Hashtbl.add named call (key, [node])
    | _ -> ()) refs;
  List.iter (fun (param, key) ->
    if param.adapter = Direct then List.iter (fun call -> Hashtbl.add named call (key, [])) param.calls) bindings;
  let actual node position =
    let slots = graph.slots in
    Option.bind (argument slots node position) (fun input ->
      match Hashtbl.find_opt named (Slot (2 * input)) with
      | Some (key, removed) -> Some (key, Direct, removed, Slot (2 * input))
      | None ->
          match slots.(2 * input) with
          | Con outer ->
              Option.bind (ignored_argument slots outer) (fun (inner, apply) ->
                  let call = Con apply in
                  Option.map (fun (key, removed) ->
                    key, Ignore_second, outer :: inner :: apply :: removed, call)
                    (Hashtbl.find_opt named call))
          | _ -> None) in
  let plans = List.map (fun (key, node) ->
    let self = owner = Some key && bindings <> [] in
    let args = if self then bindings else choose key (fun position ->
      Option.map (fun (arg, adapter, _, _) -> arg, adapter) (actual node position)) in
    key, node, self, args) refs in
  if bindings = [] && List.for_all (fun (_, _, _, args) -> args = []) plans then
    graph, template.fans, Array.map (fun key -> key, []) template.dependencies
  else begin
    let extra = List.fold_left (fun total (param, _) -> total +
      (if param.adapter = Direct then 1 else 4) * List.length param.calls) 0 bindings in
    let slots = Array.append graph.slots (Array.make (2 * extra) Era) in
    let removed = Array.make (Array.length slots / 2) false in
    let next = ref (Array.length graph.slots / 2) in
    let bypass start position =
      let rec walk node index =
        let output = 2 * node + 1 in
        match slots.(output) with
        | Con child when index > 0 -> walk child (index - 1)
        | Con child ->
            removed.(child) <- true;
            slots.(output) <- slots.(2 * child + 1);
            (match slots.(output) with Slot peer -> slots.(peer) <- Slot output | _ -> ())
        | _ -> assert false in
      walk start position in
    let dependencies = Queue.create () and added = Queue.create () in
    let reference key args =
      let index = Queue.length dependencies in
      Queue.add (key, args) dependencies;
      Ref index in
    let root = match graph.root with Con node -> node | _ -> assert false in
    let consumed = Hashtbl.create 4 in
    let targets = Hashtbl.create 8 in
    List.iter (fun (key, node, self, args) ->
      Hashtbl.add targets node (key, args);
      List.iter (fun (param, _) ->
        if not self then begin
          let _, _, nodes, call = Option.get (actual node param.position) in
          List.iter (fun index -> removed.(index) <- true) nodes;
          Hashtbl.replace consumed call ()
        end;
        bypass node param.position) (List.rev args)) plans;
    let place index value =
      slots.(index) <- value;
      match value with Slot peer -> slots.(peer) <- Slot index | _ -> () in
    List.iter (fun (param, key) ->
      bypass root param.position;
      List.iter (fun node -> removed.(node) <- true) param.fans;
      List.iter (fun call -> if not (Hashtbl.mem consumed call) then begin
        let node = !next in incr next;
        Queue.add (reference key [], Con node) added;
        match param.adapter with
        | Direct -> place (2 * node + 1) call
        | Ignore_second ->
            let outer = !next and inner = !next + 1 and apply = !next + 2 in
            next := !next + 3;
            slots.(2 * node + 1) <- Con apply;
            place (2 * outer) (Slot (2 * apply));
            slots.(2 * outer + 1) <- Con inner;
            place (2 * inner + 1) (Slot (2 * apply + 1));
            (match call with Slot index -> place index (Con outer)
            | _ -> Queue.add (Con outer, call) added)
      end) param.calls) (List.rev bindings);
    let redexes = List.filter_map (function
      | Ref _, Con node when removed.(node) -> None
      | Ref _, Con node -> let key, args = Hashtbl.find targets node in Some (reference key args, Con node)
      | pair -> Some pair) graph.redexes @ List.of_seq (Queue.to_seq added) in
    Array.fill removed !next (Array.length removed - !next) true;
    let graph, fans = compact { graph with slots; redexes } removed in
    graph, fans, Array.of_seq (Queue.to_seq dependencies)
  end