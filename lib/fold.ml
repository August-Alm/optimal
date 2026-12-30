open Pine

type stage = Off | Local | Inline | Fans | Unfold | Full

let map_ports port graph =
  { root = port graph.root; slots = Array.map port graph.slots;
    redexes = List.map (fun (left, right) -> port left, port right) graph.redexes }

let references graph =
  let keys = ref [] in
  let visit = function Ref key -> keys := key :: !keys | _ -> () in
  visit graph.root;
  Array.iter visit graph.slots;
  List.iter (fun (left, right) -> visit left; visit right) graph.redexes;
  !keys

let acyclic image =
  let size = Array.length image in
  let callers = Array.make size [] and remaining = Array.make size 0 in
  let leaves = Queue.create () in
  Array.iteri (fun caller graph ->
    let keys = references graph in
    remaining.(caller) <- List.length keys;
    if keys = [] then Queue.add caller leaves;
    List.iter (fun key -> callers.(key) <- caller :: callers.(key)) keys) image;
  while not (Queue.is_empty leaves) do
    List.iter (fun caller ->
      remaining.(caller) <- remaining.(caller) - 1;
      if remaining.(caller) = 0 then Queue.add caller leaves) callers.(Queue.take leaves)
  done;
  Array.map ((=) 0) remaining

let freshen next graph =
  let labels = Hashtbl.create 8 in
  let port = function
    | (Dup (site, node) | Sup (site, node)) as fan ->
        let label = match Hashtbl.find_opt labels site with
          | Some label -> label
          | None -> let label = !next in incr next; Hashtbl.add labels site label; label in
        (match fan with Dup _ -> Dup (label, node) | _ -> Sup (label, node))
    | other -> other in
  map_ports port graph

let reachable ?(retain = fun _ _ -> ()) image =
  let numbers = Array.make (Array.length image) (-1) in
  let pending = Queue.create () in
  let enqueue key = if numbers.(key) = -1 then begin
    numbers.(key) <- 0;
    Queue.add key pending
  end in
  enqueue 0;
  while not (Queue.is_empty pending) do
    List.iter enqueue (references image.(Queue.take pending))
  done;
  let count = ref 0 in
  Array.iteri (fun key number -> if number >= 0 then begin
    numbers.(key) <- !count; retain key !count; incr count
  end) numbers;
  let port = function Ref key -> Ref numbers.(key) | other -> other in
  let result = Array.make !count image.(0) and labels = ref 0 in
  Array.iteri (fun key number -> if number >= 0 then
    result.(number) <- freshen labels (map_ports port image.(key))) numbers;
  result, !labels

let unfold ?(preserve = fun _ -> false) image =
  let edges = Array.map references image in
  let visited = Array.make (Array.length image) (-1) in
  let rec recursive key budget = function
    | [] -> false
    | node :: _ when node = key -> true
    | _ when budget = 0 -> false
    | node :: rest when visited.(node) = key -> recursive key (budget - 1) rest
    | node :: rest ->
        visited.(node) <- key;
        recursive key (budget - 1) (List.rev_append edges.(node) rest) in
  let candidate = Array.mapi (fun key graph ->
    not (preserve key) && Array.exists (function Opr (Swi, _) -> true | _ -> false) graph.slots &&
    recursive key 512 edges.(key)) image in
  let fold original =
    let next = ref 4096 and budget = ref 512 in
    let rec known slots node = match slots.(2 * node + 1) with
      | App arg -> (match slots.(2 * arg) with Num _ -> true | _ -> known slots arg)
      | _ -> false in
    let rec drive fuel graph =
      let try_call = function
        | (Ref key, App call | App call, Ref key) when candidate.(key) && known graph.slots call ->
            let cost = Array.length image.(key).slots / 2 in
            if cost > !budget then begin budget := 0; None end else begin
              budget := !budget - cost;
              let progress = ref false in
              let expand target node = if target = key && node = call then
                  Some (freshen next image.(key)) else None in
              let result = Reduce.definition ~expand ~on_switch:(fun () -> progress := true) graph in
              if !progress && Array.length result.slots <= Array.length original.slots + 128
              then Some result else None
            end
        | _ -> None in
      if fuel = 0 then original else match List.find_map try_call graph.redexes with
        | None -> graph
        | Some result -> drive (fuel - 1) result in
    let result = drive 32 original in
    if !budget <= 0 then original else result in
  Array.map fold image

let image ?after_fusion ?(preserve = fun _ -> false) stage (instances : Instance.t array) (input : Pine.image) =
  match stage with
  | Off -> input
  | Local | Inline | Fans | Unfold | Full ->
      let local = Array.map (fun graph -> Reduce.definition graph) input in
      if stage = Local then fst (reachable local) else
      let eligible = acyclic local in
      let fold key graph = if preserve key then graph else
        let budget = ref 48 and next = ref 4096 in
        let expand key _node =
          let body = local.(key) in
          let cost = Array.length body.slots / 2 in
          if not eligible.(key) || preserve key || cost > 16 || cost > !budget then None
          else begin budget := !budget - cost; Some (freshen next body) end in
        let inlined = Reduce.definition ~expand graph in
        if stage = Inline then inlined else
        let commutations = min 32 (2 + Array.length inlined.slots / 4) in
        let folded = Reduce.definition ~commutations inlined in
        if Array.length folded.slots > Array.length inlined.slots + 16 then inlined else folded in
      let shapes = Array.make (Array.length input) (0, []) in
      let original = Array.make (Array.length input) 0 in
      let retain key number =
        original.(number) <- key;
        let item = instances.(key) in shapes.(number) <- item.arity, item.dispatch in
      let result, labels = reachable ~retain (Array.mapi fold local) in
      let result = if labels > 4096 then fst (reachable ~retain local) else result in
      if stage = Inline || stage = Fans then result else
      let unfolded = unfold ~preserve:(fun key -> preserve original.(key)) result in
      let candidates = Hashtbl.create 8 in
      let created key source sink position =
        if source < Array.length unfolded && sink < Array.length unfolded then
          Hashtbl.add candidates key (original.(source), original.(sink), position) in
      let fused = if stage = Unfold then unfolded else Fusion.image ~created ~freshen ~shapes unfolded in
      let kept = ref [] in
      let retain key number = Option.iter (fun info -> kept := (number, info) :: !kept)
        (Hashtbl.find_opt candidates key) in
      let final, labels = reachable ~retain fused in
      if labels > 4096 then result else begin
        Option.iter (fun extract -> List.iter (extract final) (List.rev !kept)) after_fusion;
        final
      end