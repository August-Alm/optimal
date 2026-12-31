open Pine

type adapter = Direct | Ignore_second
type value =
  | Callback of Template.target
  | Partial of Template.target
  | Constant of int
  | Product of int * port * port
  | Arithmetic of operator * int option
type parameter = { position : int; fans : int list; calls : port list; adapter : adapter; callback : bool }

let retained = function Arithmetic (_, None) | Partial _ -> true | _ -> false

let uses_capture (template : Template.t) =
  let slots = template.graph.slots in
  match template.graph.root, template.parameters with
  | Lam root, false :: _ :: _ ->
      (match slots.(2 * root + 1) with
      | Lam first when slots.(2 * first) <> Era ->
          (match slots.(2 * first + 1) with Lam _ -> true | _ -> false)
      | _ -> false)
  | _ -> false

let arithmetic slots outer =
  match slots.(2 * outer) with
  | Opr ((Add | Sub | Mul | Div | Rem | Eq | Lt as op), node)
    when slots.(2 * outer + 1) = Slot (2 * node + 1) && slots.(2 * node + 1) = Slot (2 * outer + 1) ->
      let literal = match slots.(2 * node) with Num value -> Some value | _ -> None in
      Some (Arithmetic (op, literal), Direct, [outer; node], Lam outer)
  | _ -> None

let references (template : Template.t) =
  List.filter_map (function
    | Ref index, App node -> Some (template.dependencies.(index), node)
    | _ -> None) template.graph.redexes

let rec argument slots node position =
  match slots.(2 * node + 1) with
  | Lam next | App next -> if position = 0 then Some next else argument slots next (position - 1)
  | _ -> None

let ignored_argument slots outer =
  match slots.(2 * outer), slots.(2 * outer + 1) with
  | Slot arg, Lam inner when arg mod 2 = 0 && slots.(2 * inner) = Era &&
      slots.(2 * inner + 1) = Slot (arg + 1) -> Some (inner, arg / 2)
  | _ -> None

let parameters ~fetch target (template : Template.t) =
  let slots = template.graph.slots in
  let refs = references template in
  let recursive = refs |> List.filter_map (fun (key, node) ->
    if key = target then Some node else None) in
  let mutual = List.filter_map (fun (key, node) ->
    if key <> target && Array.mem target (fetch key).Template.dependencies then Some node else None) refs in
  let rec forwards call node = match slots.(2 * node + 1) with
    | App input ->
        call = Slot (2 * input) ||
        (match slots.(2 * input) with
        | Lam outer -> Option.fold ~none:false ~some:(fun (_, apply) -> call = App apply)
            (ignored_argument slots outer)
        | _ -> false) || forwards call input
    | _ -> false in
  let inspect root position callback =
    let binder = Option.get (argument slots root position) in
    let forwarded = List.filter_map (fun node -> argument slots node position) recursive in
    if List.length forwarded <> List.length recursive then None else
    let fans = ref [] and calls = ref [] and inputs = ref [] in
    let rec visit = function
      | Dup (_, node) ->
          fans := node :: !fans;
          visit slots.(2 * node) && visit slots.(2 * node + 1)
      | Slot index when index mod 2 = 0 && (callback || List.mem (index / 2) forwarded) ->
          inputs := index / 2 :: !inputs; true
      | (Slot _ | Opr _ | Case _ | Select _) as call when not callback -> calls := call :: !calls; true
      | App _ as call when callback -> calls := call :: !calls; true
      | _ -> false in
    if recursive = [] && not callback then
      if mutual <> [] && visit slots.(2 * binder) && List.for_all (fun wrapper ->
          Option.fold ~none:false ~some:(fun node -> List.mem (Slot (2 * node)) !calls)
            (argument slots wrapper position)) mutual then
        Some { position; fans = !fans; calls = List.rev !calls; adapter = Direct; callback }
      else None
    else if recursive = [] then
      match refs, slots.(2 * binder) with
      | [_, wrapper], call when forwards call wrapper ->
          Some { position; fans = []; calls = [call]; adapter = Direct; callback }
      | _ -> None
    else if visit slots.(2 * binder) && !calls <> [] &&
       List.sort compare !inputs = List.sort compare forwarded then
      Some { position; fans = !fans; calls = List.rev !calls; adapter = Direct; callback }
    else None
  in
  match template.graph.root with
  | Lam root when refs <> [] ->
      List.mapi (inspect root) template.parameters |> List.filter_map Fun.id
  | _ -> []

let compact ?(relabel = true) graph removed =
  let count = ref 0 and fans = ref 0 in
  let numbers = Array.map (fun drop -> if drop then -1 else begin incr count; !count - 1 end) removed in
  let number node = let index = numbers.(node) in assert (index >= 0); index in
  let port = function
    | Dup (label, node) -> incr fans; Dup ((if relabel then !fans - 1 else label), number node)
    | other -> Reduce.relocate number other in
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
  let partials = Hashtbl.create 4 in
  List.iter (fun (param, key) -> match param.adapter, key with
    | Ignore_second, _ | _, Arithmetic (_, None) -> ()
    | Direct, _ -> List.iter (fun call -> Hashtbl.add named call (key, [])) param.calls) bindings;
  List.iter (fun (key, node) -> match graph.slots.(2 * node + 1) with
    | Slot index when index mod 2 = 0 -> Hashtbl.add named (Slot index) (Callback key, [node])
    | App apply as call ->
        Hashtbl.add named call (Callback key, [node]);
        let slots = graph.slots in
        (match slots.(2 * apply), slots.(2 * apply + 1) with
        | Slot _, _ when Hashtbl.mem named (Slot (2 * apply)) -> ()
        | Slot _, Slot index when index mod 2 = 0 ->
            Hashtbl.add partials (Slot index) (Partial key, [node; apply])
        | Slot _, App last ->
            (match slots.(2 * last), slots.(2 * last + 1) with
            | Slot index, Slot output when index mod 2 = 0 && output = index + 1 ->
                Hashtbl.add partials (Lam (index / 2)) (Partial key, [node; apply; last; index / 2])
            | _ -> ())
        | _ -> ())
    | _ -> ()) refs;
  let actual node position =
    let slots = graph.slots in
    Option.bind (argument slots node position) (fun input ->
      let call = Slot (2 * input) in
      let known = match Hashtbl.find_opt named call with
        | Some _ as found -> found
        | None -> Hashtbl.find_opt partials (match slots.(2 * input) with Lam _ as fn -> fn | _ -> call) in
      match known with
      | Some (key, removed) -> Some (key, Direct, removed, Slot (2 * input))
      | None ->
          match slots.(2 * input) with
          | Num value -> Some (Constant value, Direct, [], Slot (2 * input))
          | (Pair node | Tagged (_, node)) as product ->
              let tag = match product with Tagged (tag, _) -> tag | _ -> 0 in
              let left = slots.(2 * node) and right = slots.(2 * node + 1) in
              let closed = function Era | Num _ -> true | _ -> false in
              if closed left && closed right then
                Some (Product (tag, left, right), Direct, [node], Slot (2 * input))
              else None
          | Lam outer ->
              (match arithmetic slots outer with Some _ as value -> value | None ->
              Option.bind (ignored_argument slots outer) (fun (inner, apply) ->
                  let call = App apply in
                  Option.map (fun (key, removed) ->
                    key, Ignore_second, outer :: inner :: apply :: removed, call)
                    (Hashtbl.find_opt named call)))
          | _ -> None) in
  let plans = List.map (fun (key, node) ->
    let self = owner = Some key && bindings <> [] in
    let args = if self then bindings else choose key (fun position ->
      Option.map (fun (arg, adapter, _, _) -> arg, adapter) (actual node position)) in
    key, node, self, args) refs in
  if bindings = [] && List.for_all (fun (_, _, _, args) -> args = []) plans then
    graph, template.fans, Array.map (fun key -> key, []) template.dependencies
  else begin
    let extra = List.fold_left (fun total (param, value) -> match value with
      | Constant _ | Arithmetic _ -> total
      | Product _ -> total + List.length param.calls
      | Partial _ -> total + 2 * List.length param.calls
      | Callback _ -> total + (if param.adapter = Direct then 1 else 4) * List.length param.calls) 0 bindings in
    let slots = Array.append graph.slots (Array.make (2 * extra) Era) in
    let removed = Array.make (Array.length slots / 2) false in
    let next = ref (Array.length graph.slots / 2) in
    let bypass start position =
      let rec walk node index =
        let output = 2 * node + 1 in
        match slots.(output) with
        | (Lam child | App child) when index > 0 -> walk child (index - 1)
        | Lam child | App child ->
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
    let root = match graph.root with Lam node -> node | _ -> assert false in
    let consumed = Hashtbl.create 4 in
    let moved = Hashtbl.create 4 in
    let targets = Hashtbl.create 8 in
    let place index value =
      slots.(index) <- value;
      match value with Slot peer -> slots.(peer) <- Slot index | _ -> () in
    List.iter (fun (key, node, self, args) ->
      Hashtbl.add targets node (key, args);
      List.iter (fun (param, value) ->
        if not self then begin
          let _, _, nodes, call = Option.get (actual node param.position) in
          if retained value then begin
            let input = Option.get (argument slots node param.position) in
            match nodes with
            | [] -> ()
            | [_; operator] | [_; operator; _; _] ->
              Hashtbl.add moved (Slot (2 * operator)) (Slot (2 * input));
              place (2 * input) slots.(2 * operator)
            | _ -> assert false
          end;
          List.iter (fun index -> removed.(index) <- true) nodes;
          Hashtbl.replace consumed call ()
        end;
        if not (retained value) then bypass node param.position) (List.rev args)) plans;
    List.iter (fun (param, key) ->
      if not (retained key) then begin
        bypass root param.position;
        List.iter (fun node -> removed.(node) <- true) param.fans
      end) (List.rev bindings);
    let operators, values = List.partition (function _, (Arithmetic _ | Partial _) -> true | _ -> false) bindings in
    let applications = Hashtbl.create 8 in
    if operators <> [] then
      Array.iteri (fun index -> function App node -> Hashtbl.add applications node index | _ -> ()) slots;
    List.iter (fun (param, key) ->
      List.iter (fun call -> if not (Hashtbl.mem consumed call) then begin
        let call = Option.value (Hashtbl.find_opt moved call) ~default:call in
        match key with
        | Product (tag, left, right) ->
          let node = !next in incr next;
          slots.(2 * node) <- left;
          slots.(2 * node + 1) <- right;
          let product = if tag = 0 then Pair node else Tagged (tag, node) in
          (match call with Slot index -> place index product
          | _ -> Queue.add (product, call) added)
        | Partial target ->
          let base = !next and capture = !next + 1 in
          next := !next + 2;
          Queue.add (reference target [], App base) added;
          slots.(2 * base + 1) <- App capture;
          (match call with
          | App apply ->
            place (2 * capture) (Slot (Hashtbl.find applications apply));
            slots.(2 * capture + 1) <- call
          | Slot index ->
            place (2 * capture) slots.(index);
            place (2 * capture + 1) call
          | _ -> assert false)
        | Arithmetic (op, literal) ->
            let node = match call with App node -> node | _ -> assert false in
            let input = 2 * node in
            let operand = slots.(input) in
            (match literal with
            | Some number -> place input (Num number)
            | None -> place input (Slot (Hashtbl.find applications node)));
            (match operand with Slot peer -> place peer (Opr (op, node))
            | _ -> Queue.add (operand, Opr (op, node)) added)
        | Constant value ->
            (match call with Slot index -> place index (Num value)
            | _ -> Queue.add (Num value, call) added)
        | Callback key ->
          let node = !next in incr next;
          Queue.add (reference key [], App node) added;
          match param.adapter with
          | Direct -> place (2 * node + 1) call
          | Ignore_second ->
            let outer = !next and inner = !next + 1 and apply = !next + 2 in
            next := !next + 3;
            slots.(2 * node + 1) <- App apply;
            place (2 * outer) (Slot (2 * apply));
            slots.(2 * outer + 1) <- Lam inner;
            place (2 * inner + 1) (Slot (2 * apply + 1));
            (match call with Slot index -> place index (Lam outer)
            | _ -> Queue.add (Lam outer, call) added)
      end) param.calls) (List.rev values @ operators);
    let redexes = List.filter_map (function
      | Ref _, App node when removed.(node) -> None
      | Ref _, App node -> let key, args = Hashtbl.find targets node in Some (reference key args, App node)
      | pair -> Some pair) graph.redexes @ List.of_seq (Queue.to_seq added) in
    Array.fill removed !next (Array.length removed - !next) true;
    let graph, fans = compact { graph with slots; redexes } removed in
    graph, fans, Array.of_seq (Queue.to_seq dependencies)
  end