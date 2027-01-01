open Pine

type side = First | Second
type path = (int * side) list

let index graph =
  let slots = graph.slots in
  let principal = Array.make (Array.length slots / 2) (Era, Era) in
  let record agent peer = match agent with
    | App node | Dup (_, node) | Opr (_, node) | Case (_, node) ->
      principal.(node) <- agent, peer
    | _ -> () in
  Array.iteri (fun slot agent -> record agent (Slot slot)) slots;
  List.iter (fun (left, right) -> record left right; record right left) graph.redexes;
  let rec bind acc = function
    | Lam node when List.length acc < 16 -> bind (2 * node :: acc) slots.(2 * node + 1)
    | Lam _ -> [], Era
    | result -> List.rev acc, result in
  let parameters, body = match graph.root with
    | Lam node when slots.(2 * node) = Era -> bind [] slots.(2 * node + 1)
    | _ -> [], Era in
  slots, principal, parameters, body

let rec prefix needed observed = match needed, observed with
  | [], _ -> true
  | first :: rest, next :: tail when first = next -> prefix rest tail
  | _ -> false

let field node side = 2 * node + (if side = First then 0 else 1)

let infer image =
  let templates = Array.map index image in
  fun ?(fuel = 8192) ~key ~parameter ~(result : path) (input : path) ->
    let remaining = ref fuel in
    let spend () = decr remaining; !remaining >= 0 in
    let rec summary key parameter result input =
      if not (spend ()) || key < 0 || key >= Array.length templates || parameter < 1 then false else
      let slots, principal, parameters, body = templates.(key) in
      match List.nth_opt parameters (parameter - 1) with
      | None -> false
      | Some slot ->
        let first node = slots.(2 * node) and second node = slots.(2 * node + 1) in
        let rec origin bindings = function
          | Slot index when spend () ->
            (match List.assoc_opt index bindings with
             | Some _ as known -> known
             | None -> (match principal.(index / 2) with
               | Dup _, peer -> origin bindings peer
               | _ -> None))
          | _ -> None in
        let rec demand bindings output value =
          if not (spend ()) then false else
          match origin bindings value with
          | Some rest -> prefix rest output
          | None -> match value, output with
            | Pair node, (0, side) :: rest -> demand bindings rest slots.(field node side)
            | Tagged (tag, node), (expected, side) :: rest when tag = expected ->
              demand bindings rest slots.(field node side)
            | Slot index, _ when index mod 2 = 1 ->
              let node = index / 2 in
              (match principal.(node) with
               | Opr (Native "INT_STRING", _), peer -> demand bindings [] peer
               | Opr ((Add | Sub | Mul | Div | Rem | Eq | Lt | Native "CAT"), _), peer ->
                 demand bindings [] peer || demand bindings [] (first node)
               | Opr (Swi, _), peer -> demand bindings [] peer ||
                 (match first node with
                  | Pair arms -> demand bindings output (first arms) && demand bindings output (second arms)
                  | _ -> false)
               | Case (2, _), peer -> demand bindings [] peer ||
                 (match origin bindings peer, first node with
                  | Some ((tag, side) :: rest), Pair arms when tag = 1 || tag = 2 ->
                    (match slots.(2 * arms + tag - 1) with
                     | Lam branch -> (match first branch with
                       | Select split -> demand ((field split side, rest) :: bindings) output (second branch)
                       | _ -> false)
                     | _ -> false)
                  | None, Pair arms -> alternatives bindings output [first arms; second arms]
                  | _ -> false)
                | Case (1, _), peer -> demand bindings [] peer || alternatives bindings output [first node]
                | Case _, peer -> demand bindings [] peer
               | App _, peer -> call bindings output [first node] peer
               | _ -> false)
            | _ -> false
        and alternatives bindings output handlers =
          let compatible = function
            | Lam branch -> (match second branch, output with
              | Tagged (tag, _), (expected, _) :: _ -> tag = expected
              | Pair _, (expected, _) :: _ -> expected = 0
              | _ -> true)
            | _ -> true in
          let possible = List.filter compatible handlers in
          possible <> [] && List.for_all (function
            | Lam branch -> demand bindings output (second branch)
            | _ -> false) possible
        and call bindings output args = function
          | Slot index when index mod 2 = 1 && List.length args <= 16 ->
            (match principal.(index / 2) with
             | App node, Ref target when first node = Era && target >= 0 && target < Array.length templates ->
               let _, _, formals, _ = templates.(target) in
               List.length args = List.length formals &&
               List.exists (fun (position, actual) -> match origin bindings actual with
                 | Some rest -> summary target position output rest
                 | None -> summary target position output [] && demand bindings [] actual)
                 (List.mapi (fun index actual -> index + 1, actual) args)
             | App node, peer -> call bindings output (first node :: args) peer
             | _ -> false)
          | _ -> false in
        demand [slot, input] result body in
    summary key parameter result input

module Runs = struct
  type edge = int * side
  type key = edge * edge option * edge option
  type t = { mutable root : bool; limits : (key, int) Hashtbl.t }

  let create () = { root = false; limits = Hashtbl.create 8 }

  let split = function
    | [] -> None
    | [start] -> Some ((start, None, None), 1)
    | start :: repeated :: rest ->
      let rec count length = function
        | [] -> Some ((start, Some repeated, None), length)
        | edge :: more when edge = repeated -> count (length + 1) more
        | [last] -> Some ((start, Some repeated, Some last), length)
        | _ -> None in
      count 1 rest

  let limit summary key = Option.value ~default:0 (Hashtbl.find_opt summary.limits key)

  let add summary = function
    | [] -> summary.root <- true
    | path -> (match split path with
      | Some (key, length) when length = limit summary key + 1 ->
        Hashtbl.replace summary.limits key length
      | _ -> ())

  let needs summary = function
    | [] -> summary.root
    | path -> (match split path with
      | Some (key, length) -> length <= limit summary key
      | None -> false)

  let encode summary =
    let edge (tag, side) = `List [`Int tag; `Int (if side = First then 0 else 1)] in
    let optional = function None -> `Null | Some value -> edge value in
    let rules = Hashtbl.fold (fun (start, repeated, last) length rules ->
      `List [edge start; optional repeated; optional last; `Int length] :: rules)
      summary.limits [] in
    `List [`Bool summary.root; `List (List.sort compare rules)]
end

module Trace = struct
  exception Unsupported

  let unique_chain image root chain =
    let rec follow parent = function
      | [] -> true
      | target :: rest ->
        let graph = image.(parent) in
        let count = ref 0 in
        let visit = function Ref key when key = target -> incr count | _ -> () in
        visit graph.root;
        Array.iter visit graph.slots;
        List.iter (fun (left, right) -> visit left; visit right) graph.redexes;
        target >= 0 && target < Array.length image && !count = 1 && follow target rest in
    root >= 0 && root < Array.length image && chain <> [] && follow root chain

  type layer =
    | Integer of int
    | Opaque
    | Text
    | Constructor of int * layer Lazy.t * layer Lazy.t
    | Closure of (layer Lazy.t -> layer)

  let word number = (number lsl 3) asr 3

  let strict_fold ?(record = fun _ _ -> ()) image key (slots, principal, parameters, result) =
    if not (unique_chain image key [key]) then None else
    let first node = slots.(2 * node) and second node = slots.(2 * node + 1) in
    let rec actuals args = function
      | Slot address when address mod 2 = 1 && List.length args <= 16 ->
        (match principal.(address / 2) with
         | App node, Ref callee when key = callee && first node = Era &&
             List.length args = List.length parameters -> Some args
         | App node, peer -> actuals (first node :: args) peer
         | _ -> None)
      | _ -> None in
    let candidate parameter =
      let fuel = ref (4 * Array.length slots) in
      let base = ref false and recursive = ref false in
      let spend () = decr fuel; !fuel >= 0 in
      let rec depends arithmetic = function
        | Slot address when spend () ->
          address = parameter || (match principal.(address / 2) with
          | Dup _, peer -> depends arithmetic peer
          | Opr ((Add | Sub | Mul | Eq | Lt), node), peer when arithmetic && address mod 2 = 1 ->
            depends true peer || depends true (first node)
          | _ -> false)
        | _ -> false in
      let rec exits guards value =
        if not (spend ()) then false else if depends false value then (base := true; true) else
        match value with
        | Slot address when address mod 2 = 1 ->
          (match principal.(address / 2) with
           | Case (2, node), peer -> (match first node with
             | Pair arms -> branch guards peer 1 (first arms) && branch guards peer 2 (second arms)
             | _ -> false)
           | App _, _ -> (match actuals [] value with
             | Some args ->
               recursive := true;
               let update = List.assoc parameter (List.combine parameters args) in
               record guards update;
               depends true update
             | None -> false)
           | _ -> false)
        | _ -> false
      and branch guards peer tag = function
        | Lam node -> exits ((peer, tag, first node) :: guards) (second node)
        | _ -> false in
      exits [] result && !base && !recursive in
    List.find_opt candidate parameters

  let run ?instance ?(arguments = []) ?summarize image ~fuel ~key ~slot ~bindings ~watch ~observe =
    let templates = Array.map index image in
    let folds = match summarize with
      | None -> [||]
      | Some _ -> Array.mapi (strict_fold image) templates in
    let watchers = Array.make (Array.length image) [] in
    List.iter (fun ((chain, position, depth, _) as query) -> match chain with
      | target :: _ when target >= 0 && target < Array.length templates ->
        let _, _, formals, _ = templates.(target) in
        if position < 1 || position > List.length formals || depth < 0 then
          invalid_arg "invalid argument watch";
        watchers.(target) <- query :: watchers.(target)
      | _ -> invalid_arg "unknown demand target") arguments;
    let remaining = ref fuel and instances = ref 0 in
    let spend () =
      if !remaining <= 0 then raise Unsupported;
      decr remaining in
    let rec track visit depth route value =
      visit route;
      match value with
      | Constructor (tag, left, right) when depth <> 0 ->
        let child side body = lazy (track visit (depth - 1) ((tag, side) :: route) (Lazy.force body)) in
        Constructor (tag, child First left, child Second right)
      | _ -> value in
    let rec enter parents target =
      let chain = target :: parents in
      let _, _, parameters, _ = templates.(target) in
      let rec apply env = function
        | parameter :: rest -> Closure (fun arg -> apply ((parameter, arg) :: env) rest)
        | [] ->
          let _, _, _, body = templates.(target) in
          let env = List.fold_left (fun env (requested, position, depth, start) ->
            if requested <> chain then env else
            let address = List.nth parameters (position - 1) in
            let actual = List.assoc address env and visit = start () in
            (address, lazy (track visit depth [] (Lazy.force actual))) :: env) env watchers.(target) in
          match summarize, parents with
          | Some skipped, caller :: _ when caller = target && folds.(target) <> None ->
            let address = Option.get folds.(target) in
            ignore (Lazy.force (List.assoc address env));
            skipped target;
            Opaque
          | _ when target <> watch -> read chain target env body
          | _ -> begin
            incr instances;
            let current = !instances in
            let value = read chain target env body in
            match instance with
            | Some selected when selected <> current -> value
            | _ -> track (observe current) (-1) [] value
          end in
      apply [] parameters
    and read chain target env port =
      spend ();
      let slots, principal, _, _ = templates.(target) in
      let eval = read chain target env in
      let arg node = slots.(2 * node) and body node = slots.(2 * node + 1) in
      let construct tag node = Constructor (tag, lazy (eval (arg node)), lazy (eval (body node))) in
      match port with
      | Num number -> Integer (word number)
      | Buf _ -> Text
      | Pair node -> construct 0 node
      | Tagged (tag, node) -> construct tag node
      | Lam node -> Closure (fun actual -> read chain target ((2 * node, actual) :: env) (body node))
      | Slot address ->
        (match List.assoc_opt address env with
         | Some actual -> Lazy.force actual
         | None ->
           let node = address / 2 in
           match principal.(node) with
           | Dup _, peer -> eval peer
           | _ when address mod 2 = 0 -> raise Unsupported
           | App _, Ref callee when arg node = Era -> enter chain callee
           | App _, peer -> (match eval peer with
             | Closure apply -> apply (lazy (eval (arg node)))
             | _ -> raise Unsupported)
           | Case (count, _), peer ->
             let tag, left, right = match eval peer with
               | Constructor (tag, left, right) -> tag, left, right
               | _ -> raise Unsupported in
             let branch = match count, arg node with
               | 1, Lam handler when tag = 0 || tag = 1 -> handler
               | 2, Pair arms when tag = 1 || tag = 2 ->
                 (match slots.(2 * arms + tag - 1) with Lam handler -> handler | _ -> raise Unsupported)
               | _ -> raise Unsupported in
             let rec bind env address value = match slots.(address) with
               | Select split ->
                 let child side = lazy (match Lazy.force value with
                   | Constructor (0, first, second) -> Lazy.force (if side = First then first else second)
                   | _ -> raise Unsupported) in
                 bind (bind env (2 * split) (child First)) (2 * split + 1) (child Second)
               | _ -> (address, value) :: env in
             (match arg branch with
              | Select split ->
                let fields = bind (bind env (2 * split) left) (2 * split + 1) right in
                read chain target fields (body branch)
              | Era -> eval (body branch)
              | _ -> raise Unsupported)
           | Opr (operator, _), peer ->
             let integer value = match eval value with Integer number -> number | _ -> raise Unsupported in
             let binary operation =
               let left = integer peer in
               Integer (word (operation left (integer (arg node)))) in
             (match operator with
              | Swi -> (match arg node with
                | Pair arms -> eval (if integer peer = 0 then arg arms else body arms)
                | _ -> raise Unsupported)
              | Add -> binary ( + ) | Sub -> binary ( - ) | Mul -> binary ( * )
              | Eq -> binary (fun left right -> Bool.to_int (left = right))
              | Lt -> binary (fun left right -> Bool.to_int (left < right))
              | Native "INT_STRING" -> (match eval peer with Integer _ | Opaque -> Text | _ -> raise Unsupported)
              | Native "CAT" -> (match eval peer with
                | Text -> (match eval (arg node) with Text -> Text | _ -> raise Unsupported)
                | _ -> raise Unsupported)
              | _ -> raise Unsupported)
           | _ -> raise Unsupported)
      | _ -> raise Unsupported in
    if key < 0 || key >= Array.length templates || slot < 0 || slot >= Array.length image.(key).slots
    then invalid_arg "invalid demand trace root";
    let slots, _, _, _ = templates.(key) in
    try Some (read [] key bindings slots.(slot)) with Unsupported | Stack_overflow | Lazy.Undefined -> None

  let report ?(summary = false) ?(compact = false) image key slot fuel watch instance inputs queries =
    let started = Sys.time () in
    let bindings = List.map (function
      | `List [`Int address; `Int number] -> address, lazy (Integer (word number))
      | _ -> invalid_arg "expected [slot, number]") inputs in
    let emit label route =
      let edge (tag, side) = `List [`Int tag; `Int (if side = First then 0 else 1)] in
      Printf.eprintf "%s %s\n" label (Yojson.Safe.to_string (`List (List.rev_map edge route))) in
    let observe current = emit (Printf.sprintf "modal-use %d" current) in
    let summaries = Array.init (List.length queries) (fun _ -> Runs.create ()) in
    let complete = Array.make (Array.length summaries) false in
    let arguments = List.mapi (fun query -> function
      | `List [`List keys; `Int position; `Int depth] when position > 0 && depth >= 0 ->
        let chain = List.map Yojson.Safe.Util.to_int keys in
        let unique = unique_chain image key chain in
        Printf.eprintf "modal-unique %d %b\n" query unique;
        let count = ref 0 in
        let start () =
          incr count;
          Printf.eprintf "modal-enter %d %d\n" query !count;
          complete.(query) <- unique && !count = 1;
          if compact then fun route -> Runs.add summaries.(query) (List.rev route)
          else emit (Printf.sprintf "modal-argument %d %d" query !count) in
        List.rev chain, position, depth, start
      | _ -> invalid_arg "expected [call chain, parameter, depth]") queries in
    let skipped = Array.make (Array.length image) 0 in
    let summarize = if summary then Some (fun target -> skipped.(target) <- skipped.(target) + 1) else None in
    let result = run ?instance ?summarize ~arguments image ~fuel ~key ~slot ~bindings ~watch ~observe in
    if compact && Option.is_some result then Array.iteri (fun query rules ->
      if complete.(query) && rules.Runs.root then
        Printf.eprintf "modal-runs %d %s\n" query (Yojson.Safe.to_string (Runs.encode rules))) summaries;
    Array.iteri (fun target count -> if count > 0 then
      Printf.eprintf "modal-skipped %d %d\n" target count) skipped;
    if compact then Printf.eprintf "modal-runs-ms %.2f\n" (1000. *. (Sys.time () -. started));
    Printf.eprintf "modal-trace %s\n" (match result with
      | Some Text -> "text" | Some (Integer _) -> "integer" | Some Opaque -> "opaque"
      | Some (Constructor _) -> "constructor" | Some (Closure _) -> "closure" | None -> "unknown")
end

module Transitions = struct
  type rule = { tags : int array; fields : int array }

  type transfer = { root : int; on_field : int array }

  let transfers image =
    let needs = infer image in
    Array.mapi (fun key graph ->
      let slots, principal, parameters, body = index graph in
      let rec source fuel = function
        | Slot address when List.mem address parameters -> Some address
        | Slot address when fuel > 0 -> (match principal.(address / 2) with
          | Dup _, peer -> source (fuel - 1) peer
          | _ -> None)
        | _ -> None in
      let selected = match body with
        | Slot address when address mod 2 = 1 ->
          (match principal.(address / 2) with
             | Case (2, node), peer -> Option.map (fun formal -> formal, slots.(2 * node))
               (source (Array.length slots) peer)
           | _ -> None)
        | _ -> None in
      List.mapi (fun position formal -> match selected with
        | Some (input, Pair arms) when input = formal ->
          Array.init 2 (fun branch ->
            let mask result =
              let requires side bit =
                if needs ~key ~parameter:(position + 1) ~result [branch + 1, side] then bit else 0 in
              requires First 1 lor requires Second 2 in
            let root = mask [] in
            let on_field = Array.make 6 0 in
            (match slots.(2 * arms + branch) with
             | Lam handler ->
               let output = match slots.(2 * handler + 1) with
                 | Pair _ -> Some 0 | Tagged (tag, _) -> Some tag | _ -> None in
               (match output with
                | Some tag when tag >= 0 && tag <= 2 ->
                  List.iteri (fun index side ->
                    on_field.(2 * tag + index) <- mask [tag, side] land lnot root) [First; Second]
                | _ -> ())
             | _ -> ());
            {root; on_field})
        | _ -> [||]) parameters |> Array.of_list) image

  let apply transfer ~tag ~fields =
    if tag < 0 || tag > 2 then transfer.root else
    let take side = if fields land (1 lsl side) = 0 then 0 else transfer.on_field.(2 * tag + side) in
    transfer.root lor take 0 lor take 1

  type step = Stop | Consume of int | Return of int * side * bool

  let recursive image transfers =
    let templates = Array.map index image in
    Array.mapi (fun key graph ->
      let slots, principal, parameters, body = templates.(key) in
      let first node = slots.(2 * node) and second node = slots.(2 * node + 1) in
      let selected target position =
        position < Array.length transfers.(target) && Array.length transfers.(target).(position) = 2 in
      let rec call args = function
        | Slot address when address mod 2 = 1 && List.length args <= 16 ->
          (match principal.(address / 2) with
           | App node, Ref target when first node = Era && target >= 0 && target < Array.length image &&
               List.length args = Array.length transfers.(target) -> Some (target, args)
           | App node, peer -> call (first node :: args) peer
           | _ -> None)
        | _ -> None in
      let feeds target args input =
        List.exists Fun.id (List.mapi (fun position actual ->
          selected target position && actual = input) args) in
      let step input result =
        let budget = ref (Array.length graph.slots + 1) in
        let rec strict value =
          decr budget;
          if !budget < 0 then Stop else match call [] value with
          | Some (target, args) when feeds target args input -> Consume target
          | _ -> match value with
            | Slot address when address mod 2 = 1 ->
              (match principal.(address / 2) with
               | Opr ((Add | Sub | Mul | Eq | Lt | Native "CAT"), node), peer ->
                 (match strict peer with Stop -> strict (first node) | found -> found)
               | Opr (Native "INT_STRING", _), peer -> strict peer
               | _ -> Stop)
            | _ -> Stop in
        match result with
        | Tagged (tag, node) when tag = 1 || tag = 2 ->
          let project side =
            let value = slots.(field node side) in
            if value = input then Return (tag, side, false) else match call [] value with
            | Some (target, args) when target = key && feeds target args input -> Return (tag, side, true)
            | _ -> Stop in
          (match project First with Stop -> project Second | found -> found)
        | _ -> strict result in
      Array.init 2 (fun branch ->
        let fields = Array.make 2 Stop in
        (match body with
         | Slot address when List.exists Fun.id (List.mapi (fun pos _ -> selected key pos) parameters) ->
           (match first (address / 2) with
            | Pair arms -> (match slots.(2 * arms + branch) with
              | Lam handler -> (match first handler with
                | Select split -> Array.iteri (fun side _ ->
                    fields.(side) <- step (Slot (2 * split + side)) (second handler)) fields
                | _ -> ())
              | _ -> ())
            | _ -> ())
         | _ -> ());
        fields)) image

  let compile image = Array.mapi (fun key graph ->
    let ((slots, principal, parameters, _) as template) = index graph in
    let arity = List.length parameters in
    if arity = 0 || arity > 3 then None else
    let pending = ref None in
    let record guards update = pending := Some (guards, update) in
    let accumulator = Trace.strict_fold ~record image key template in
    match accumulator, !pending with
    | None, _ | _, None -> None
    | Some _, Some (guards, update) ->
      let tags = Array.make arity 0 and fields = Array.make arity 0 in
      let formals = List.mapi (fun position address -> address, position) parameters in
      let budget = ref (4 * Array.length slots) in
      let rec follow bindings arithmetic = function
        | Slot address when !budget > 0 ->
          decr budget;
          (match List.assoc_opt address bindings with
           | Some value -> [value]
           | None -> (match principal.(address / 2) with
             | Dup _, peer -> follow bindings arithmetic peer
             | Opr ((Add | Sub | Mul | Eq | Lt), node), peer when arithmetic && address mod 2 = 1 ->
               follow bindings true peer @ follow bindings true slots.(2 * node)
             | _ -> []))
        | _ -> [] in
      let rec bind bindings = function
        | [] ->
          List.iter (fun (position, bit) -> fields.(position) <- fields.(position) lor bit)
            (follow bindings true update);
          if Array.exists ((<>) 0) fields then Some {tags; fields} else None
        | (peer, tag, Select node) :: rest ->
          (match follow formals false peer with
           | [position] when tags.(position) = 0 ->
             tags.(position) <- tag;
             bind ((2 * node, (position, 1)) :: (2 * node + 1, (position, 2)) :: bindings) rest
           | _ -> None)
        | _ -> None in
      bind [] guards) image

  let forward rules graph =
    let slots, principal, parameters, body = index graph in
    let arity = List.length parameters in
    let positions = List.mapi (fun position address -> address, position) parameters in
    let rec call args = function
      | Slot address when address mod 2 = 1 && List.length args <= 3 ->
        (match principal.(address / 2) with
         | App node, Ref key when slots.(2 * node) = Era && key >= 0 && key < Array.length rules ->
           (match rules.(key) with
            | Some rule when Array.length rule.tags = List.length args ->
              let tags = Array.make arity 0 and fields = Array.make arity 0 in
              let bind index actual =
                if rule.tags.(index) = 0 then true else match actual with
                | Slot slot -> (match List.assoc_opt slot positions with
                  | Some formal when tags.(formal) = 0 ->
                    tags.(formal) <- rule.tags.(index);
                    fields.(formal) <- rule.fields.(index);
                    true
                  | _ -> false)
                | _ -> false in
              if List.for_all Fun.id (List.mapi bind args) then Some {tags; fields} else None
            | _ -> None)
         | App node, peer -> call (slots.(2 * node) :: args) peer
         | _ -> None)
      | _ -> None in
    if arity = 0 || arity > 3 then None else call [] body

  let forwarded image rules = Array.map (forward rules) image

  type distribution = { splitter : int; outer : int; inner : int; output : int }

  let distributions image =
    let exception Unknown in
    let require condition = if not condition then raise Unknown in
    let templates = Array.map index image in
    let template key =
      let slots, principal, parameters, body = templates.(key) in
      let input = match parameters with [formal] -> Slot formal | _ -> raise Unknown in
      let first node = slots.(2 * node) and second node = slots.(2 * node + 1) in
      let rec origin fuel value = match value with
        | Slot address when value <> input && fuel > 0 ->
          (match principal.(address / 2) with Dup _, peer -> origin (fuel - 1) peer | _ -> value)
        | _ -> value in
      let edge = function
        | Slot address when address mod 2 = 1 -> principal.(address / 2)
        | _ -> raise Unknown in
      let call actual result = match edge result with
        | App node, previous when origin 8 (first node) = actual ->
          (match edge previous with
           | App erased, Ref target when first erased = Era && target >= 0 && target < Array.length image -> target
           | _ -> raise Unknown)
        | _ -> raise Unknown in
      let branch expected tag result = match edge result with
        | Case (count, node), peer ->
          let handler = match count, first node with
            | 1, Lam handler when tag = 0 -> handler
            | 2, Pair arms when tag = 1 || tag = 2 ->
              (match slots.(2 * arms + tag - 1) with Lam handler -> handler | _ -> raise Unknown)
            | _ -> raise Unknown in
          require (expected (origin 8 peer));
          (match first handler with
           | Select split -> Slot (2 * split), Slot (2 * split + 1), second handler
           | _ -> raise Unknown)
        | _ -> raise Unknown in
      let unpack actual tag result =
        let product, _, selected = branch actual tag result in
        branch ((=) product) 0 selected in
      input, body, first, second, call, branch, unpack in
    let tag = function Tagged ((1 | 2 as tag), node) -> tag, node | _ -> raise Unknown in
    let check key outer inner success =
      let input, body, first, second, call, branch, unpack = template key in
      let _, _, selected = branch ((=) input) outer body in
      let splitter = ref None in
      let column, remainder, result = unpack (fun peer -> splitter := Some (call input peer); true) success selected in
      let output, node = tag result in
      require (first node = column && call remainder (second node) = key);
      let splitter = match !splitter with Some target -> target | None -> raise Unknown in
      let input, body, first, second, call, branch, unpack = template splitter in
      let _, _, base = branch ((=) input) (3 - outer) body in
      let base_tag, base_node = tag base in
      require (base_tag = success);
      (match first base_node with
       | Pair product -> require (fst (tag (first product)) = 3 - outer && fst (tag (second product)) = 3 - outer)
       | _ -> raise Unknown);
      let item, rest, inspect = branch ((=) input) outer body in
      let payload, tail, recur = branch ((=) item) inner inspect in
      let left, right, result = unpack (fun peer -> call rest peer = splitter) success recur in
      let result_tag, result_node = tag result in
      require (result_tag = success);
      let rebuilt head more value =
        let label, node = tag value in
        require (label = outer && first node = head && second node = more) in
      (match first result_node with
       | Pair product -> rebuilt payload left (first product); rebuilt tail right (second product)
       | _ -> raise Unknown);
      {splitter; outer; inner; output} in
    Array.mapi (fun key _ ->
      List.find_map (fun bits ->
        let label shift = 1 + ((bits lsr shift) land 1) in
        try Some (check key (label 0) (label 1) (label 2)) with Unknown -> None)
        (List.init 8 Fun.id)) image
end

let report image filename =
  let query = infer image in
  let route = function
    | `List edges -> List.map (function
        | `List [`Int tag; `Int 0] -> tag, First
        | `List [`Int tag; `Int 1] -> tag, Second
        | _ -> invalid_arg "expected [tag, side]") edges
    | _ -> invalid_arg "expected a demand path" in
  Yojson.Safe.from_file filename |> Yojson.Safe.Util.to_list |> List.iteri (fun index -> function
    | `List [`String "trace"; `Int key; `Int slot; `Int fuel; `Int watch; `Int instance; `List inputs] ->
      Trace.report image key slot fuel watch (if instance = 0 then None else Some instance) inputs []
    | `List [`String (("arguments" | "summary" | "runs") as mode); `Int key; `Int slot; `Int fuel; `List inputs; `List queries] ->
      Trace.report ~summary:(mode <> "arguments") ~compact:(mode = "runs") image key slot fuel (-1) None inputs queries
    | `List [`Int key; `Int parameter; output; input] ->
      let needed = query ~key ~parameter ~result:(route output) (route input) in
      Printf.eprintf "modal-path %d %b\n" index needed
    | _ -> invalid_arg "expected [key, parameter, result path, input path]")