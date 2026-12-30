open Pine

exception Unsupported

let binder = function Lam node -> node | _ -> raise Unsupported
let application = function App node -> node | _ -> raise Unsupported

let rec descend role slots index count =
  if count = 0 then index else descend role slots (2 * role slots.(index) + 1) (count - 1)

let branches graph inputs fields =
  let slots = graph.slots in
  let result = descend binder slots (2 * binder graph.root + 1) inputs in
  let finish = match slots.(result) with Slot index -> index | _ -> raise Unsupported in
  let branches = match fields with
    | [] ->
        if finish mod 2 <> 1 || not (Array.mem (Opr (Swi, finish / 2)) slots) then raise Unsupported;
        let pair = match slots.(finish - 1) with Pair node -> 2 * node | _ -> raise Unsupported in
        [pair; pair + 1]
    | _ ->
        let count = List.length fields in
        if finish mod 2 <> 1 || slots.(result - 1) <> Case (count, finish / 2) then raise Unsupported;
        let rec bodies index count =
          if count = 1 then [2 * binder slots.(index) + 1] else
          match slots.(index) with
          | Pair node -> bodies (2 * node) (count / 2) @ bodies (2 * node + 1) (count - count / 2)
          | _ -> raise Unsupported in
        bodies (finish - 1) count in
  result, finish, branches

let collection graph arity =
  let slots = graph.slots in
  let rec find index edge =
    let node = binder edge in
    match slots.(2 * node) with
    | Case (_, branch) when index < arity - 1 ->
        let result = descend binder slots (2 * node + 1) (arity - index - 1) in
        if slots.(result) = Slot (2 * branch + 1) then index else raise Unsupported
    | _ when index < arity - 1 -> find (index + 1) slots.(2 * node + 1)
    | _ -> raise Unsupported in
  find 0 slots.(2 * binder graph.root + 1)

let compose producer inputs fields arity position =
  let result, finish, results = branches producer inputs fields in
  let first = producer.slots.(2 * binder producer.root + 1) in
  let slots = Dynarray.of_array producer.slots and pairs = ref producer.redexes in
  let set = Dynarray.set slots and get = Dynarray.get slots in
  let node () =
    let index = Dynarray.length slots in
    Dynarray.add_last slots Era; Dynarray.add_last slots Era;
    index in
  let place index value =
    set index value;
    match value with Slot peer -> set peer (Slot index) | _ -> () in
  let attach make index =
    let next = node () in set index (make (next / 2)); next in
  let bind = attach (fun index -> Lam index) and apply = attach (fun index -> App index) in
  let parameters = arity - 1 in
  let outer = ref (2 * binder producer.root + 1) and output = ref finish in
  for _param = 1 to parameters do
    let parameter = bind !outer and application = apply !output in
    place application (Slot parameter);
    outer := parameter + 1;
    output := application + 1
  done;
  set !outer first;
  place !output (Slot result);
  List.iter (fun result ->
    let value = get result in
    let wrapper = node () in
    pairs := (Ref (-1), App (wrapper / 2)) :: !pairs;
    let body = ref result and call = ref (wrapper + 1) in
    let collection = ref 0 in
    for index = 0 to arity - 1 do
      let application = apply !call in
      if index = position then collection := application else begin
        let parameter = bind !body in
        place application (Slot parameter);
        body := parameter + 1
      end;
      call := application + 1
    done;
    place !collection value;
    place !body (Slot !call)) results;
  { producer with slots = Dynarray.to_array slots; redexes = !pairs }

let calls graph = List.filter_map (function
  | Ref key, App node | App node, Ref key -> Some (node, key)
  | _ -> None) graph.redexes

let rewrite ~arity ~position ~lookup graph =
  let slots = Array.copy graph.slots in
  let targets = Hashtbl.create 8 and producers = Hashtbl.create 8 in
  let entries = calls graph in
  List.iter (fun (wrapper, key) ->
    match slots.(2 * wrapper + 1) with
    | App arg when arity key > 0 ->
      (try
         let output = descend application slots (2 * wrapper + 1) (arity key) in
         match slots.(output) with
         | Slot input -> Hashtbl.add producers input (wrapper, arg, output, key)
         | _ -> ()
       with Unsupported -> ())
    | _ -> ()) entries;
  let changed = ref false in
  List.iter (fun (wrapper, consumer) ->
    if arity consumer > 0 && not (Hashtbl.mem targets wrapper) then
      try
        let count = arity consumer and index = position consumer in
        let input = descend application slots (2 * wrapper + 1) count - 1 in
        let selected = descend application slots (2 * wrapper + 1) (index + 1) - 1 in
        let source, arg, output, producer = Hashtbl.find producers selected in
        if source <> wrapper && not (Hashtbl.mem targets source) then begin
          let replacement = lookup producer consumer in
          Hashtbl.add targets source None;
          Hashtbl.add targets wrapper (Some replacement);
          let current = ref selected in
          for _param = index + 1 to count - 1 do
            let next = 2 * application slots.(!current + 1) in
            slots.(!current) <- slots.(next);
            (match slots.(!current) with Slot peer -> slots.(peer) <- Slot !current | _ -> ());
            current := next
          done;
          slots.(input) <- slots.(2 * arg);
          (match slots.(input) with Slot peer -> slots.(peer) <- Slot input | _ -> ());
          if output <> 2 * arg + 1 then begin
            slots.(output) <- slots.(input + 1);
            (match slots.(output) with Slot peer -> slots.(peer) <- Slot output | _ -> ());
            slots.(input + 1) <- slots.(2 * arg + 1)
          end;
          List.iter (fun node -> slots.(2 * node) <- Era; slots.(2 * node + 1) <- Era) [source; arg];
          changed := true
        end
      with Not_found | Unsupported -> ()) entries;
  if not !changed then None else
  let redexes = List.filter_map (function
    | (Ref _, App node | App node, Ref _) as pair ->
        (match Hashtbl.find_opt targets node with
         | Some replacement -> Option.map (fun key -> Ref key, App node) replacement
         | None -> Some pair)
    | pair -> Some pair) graph.redexes in
  Some (Reduce.definition { graph with slots; redexes })

let image ?(created = fun _ _ _ _ -> ()) ~freshen ~shapes input =
  let graphs = Dynarray.of_array input and memo = Hashtbl.create 16 in
  let shapes = Dynarray.of_array (Array.sub shapes 0 (Array.length input)) in
  let shape = Dynarray.get shapes in
  let arity key = fst (shape key) in
  let position key =
    let count, fields = shape key in
    if fields <> [] then count - 1 else collection (Dynarray.get graphs key) count in
  let recursive key = List.exists (fun (_, target) -> target = key) (calls (Dynarray.get graphs key)) in
  let make producer consumer =
    let inputs, fields = shape producer and count = arity consumer in
    if not (recursive producer) || not (recursive consumer)
       || inputs + count > 16 || List.length fields > 8 then raise Unsupported;
    let source = Dynarray.get graphs producer and sink = Dynarray.get graphs consumer in
    let size = Array.length source.slots + Array.length sink.slots in
    if size > 512 then raise Unsupported;
    let next = ref 0 in
    let source = freshen next source in
    let expand key _node = if key = -1 then Some (freshen next sink) else None in
    let combined = Reduce.definition ~expand (compose source inputs fields count (position consumer)) in
    let key = Dynarray.length graphs in
    let lookup left right = if left = producer && right = consumer then key else raise Unsupported in
    match rewrite ~arity ~position ~lookup combined with
    | Some body when Array.length body.slots <= size &&
        not (List.exists (fun (_, target) -> target = producer || target = consumer) (calls body)) ->
        Dynarray.add_last graphs body;
        Dynarray.add_last shapes (inputs + count - 1, fields);
        created key producer consumer (position consumer);
        key
    | _ -> raise Unsupported in
  let lookup producer consumer =
    let pair = producer, consumer in
    match Hashtbl.find_opt memo pair with
    | Some (Some key) -> key
    | Some None -> raise Unsupported
    | None ->
        if Hashtbl.length memo >= 64 then raise Unsupported;
        Hashtbl.add memo pair None;
        let key = make producer consumer in
        Hashtbl.replace memo pair (Some key); key in
  let rec simplify graph = match rewrite ~arity ~position ~lookup graph with
    | None -> graph
    | Some shorter -> simplify shorter in
  Array.iteri (fun index graph ->
    Dynarray.set graphs index (simplify graph)) input;
  Dynarray.to_array graphs