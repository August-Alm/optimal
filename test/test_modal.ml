open Optimal.Pine
open Optimal.Modal

let check graph expected =
  let before = Marshal.to_string graph [] in
  let actual = ref [] in
  analyze graph (fun node kind summary ->
    actual := (node, kind, Option.map Inputs.elements summary) :: !actual);
  assert (List.rev !actual = expected);
  assert (Marshal.to_string graph [] = before)

let () =
  let shared producer = { root = Pair 0; slots = [|Slot 2; Slot 3; Slot 0; Slot 1|];
    redexes = [Dup (42, 1), producer] } in
  check (shared (Num 7)) [0, Constructor, Some []; 1, Fan, Some []];
  check (shared (Ref 0)) [0, Constructor, None; 1, Fan, None];
  check { root = Slot 1; slots = [|Dup (0, 0); Era|]; redexes = [] } [0, Fan, None];
  check { root = Lam 0; slots = [|Era; Lam 1; Slot 6; Lam 2;
    Slot 7; Tagged (9, 3); Slot 2; Slot 4|]; redexes = [] }
    [3, Constructor, Some [1; 2]];
  check { root = Lam 0; slots = [|Era; Lam 1; Dup (1, 2); Pair 3;
    Slot 6; Slot 7; Slot 4; Slot 5|]; redexes = [] }
    [2, Fan, Some [1]; 3, Constructor, Some [1]];
  check { root = Lam 0; slots = [|Era; Lam 1; Dup (1, 2); Slot 11;
    Opr (Mul, 3); Opr (Mul, 4); Num 2; Opr (Add, 5); Num 3; Slot 10; Slot 9; Slot 3|];
    redexes = [] }
    [2, Fan, Some [1]; 3, Operands, Some [1]; 4, Operands, Some [1];
     5, Operands, None; 5, Shared_cut, Some [1]];
  check { root = Tagged (2, 0); slots = [|Era; Num 0|]; redexes = [] } [0, Constructor, None];
  check { root = Lam 0; slots = [|Era; Lam 1; Opr (Add, 3); Lam 2; Slot 6; Slot 7; Slot 4; Slot 5|];
    redexes = [] } [3, Operands, Some [1; 2]; 3, No_shared_fan, None];
  check { root = Lam 0; slots = [|Era; Slot 5; Opr (Add, 2); Slot 4; Slot 3; Slot 1|];
    redexes = [Ref 0, Dup (2, 1)] }
    [1, Fan, None; 2, Operands, None; 2, Shared_cut, None]

let () =
  let open Optimal.Path_demand in
  let rebuild = {root = Lam 0; slots = [|
    Era; Lam 1; Case (2, 2); Slot 5; Pair 3; Slot 3; Lam 4; Lam 5;
    Era; Num 0; Select 6; Tagged (2, 7); Slot 14; Slot 18; Slot 12; Slot 19;
    Era; App 9; Slot 13; Slot 15|]; redexes = [App 8, Ref 0]} in
  let query = infer [|rebuild|] ~key:0 ~parameter:1 in
  let tail = 2, Second and head = 2, First in
  let path = List.init 123 (fun _ -> tail) @ [head] in
  assert (query ~result:[] []);
  assert (not (query ~result:[] [head]));
  assert (query ~result:path path);
  assert (not (query ~result:[tail] path));
  assert (not (query ~result:path [1, Second]));
  assert (not (query ~fuel:8 ~result:path path));
  let transfer graph = (Transitions.transfers [|graph|]).(0).(0).(1) in
  let producer = transfer rebuild in
  assert (producer.root = 0);
  assert (Transitions.apply producer ~tag:2 ~fields:1 = 1);
  assert (Transitions.apply producer ~tag:2 ~fields:2 = 2);
  assert (Transitions.apply producer ~tag:1 ~fields:3 = 0);
  let render = {rebuild with slots = Array.append rebuild.slots [|Era; Opr (Native "CAT", 7)|]} in
  render.slots.(11) <- Slot 15;
  render.slots.(12) <- Opr (Native "INT_STRING", 10);
  render.slots.(14) <- Slot 19;
  render.slots.(15) <- Slot 11;
  render.slots.(19) <- Slot 14;
  let rendered = transfer render in
  assert (Transitions.apply producer ~tag:2 ~fields:rendered.root = 3);
  let steps graph =
    let image = [|graph|] in
    (Transitions.recursive image (Transitions.transfers image)).(0) in
  assert ((steps rebuild).(1) = Transitions.[|Return (2, First, false); Return (2, Second, true)|]);
  assert ((steps rebuild).(0) = Transitions.[|Stop; Stop|]);
  assert ((steps render).(1) = Transitions.[|Stop; Consume 0|]);
  let fold payload =
    let graph = {rebuild with slots = Array.copy rebuild.slots} in
    graph.slots.(11) <- Slot 15;
    graph.slots.(15) <- Slot 11;
    graph.slots.(19) <- Opr (Add, 7);
    if not payload then (graph.slots.(12) <- Era; graph.slots.(14) <- Num 1);
    assert ((steps graph).(1) = Transitions.[|Stop; Consume 0|]);
    assert (Transitions.apply producer ~tag:2 ~fields:(transfer graph).root = (if payload then 3 else 2));
    infer [|graph|] ~key:0 ~parameter:1 ~result:[] in
  let length = fold false and sum = fold true in
  assert (length (List.init 123 (fun _ -> tail)));
  assert (not (length path));
  assert (sum path);
  let branch = {root = Lam 0; slots = [|
    Era; Lam 1; Slot 18; Lam 2; Case (2, 3); Slot 7; Pair 4; Slot 5;
    Lam 5; Lam 6; Era; Tagged (1, 7); Era; Tagged (2, 9); Era; Era;
    Era; Era; Slot 2; Era|]; redexes = []} in
  let choose = infer [|branch|] ~key:0 ~parameter:1 in
  assert (not (choose ~result:[] []));
  assert (choose ~result:[head] []);
  assert (not (choose ~result:[tail] []));
  assert (not (choose ~result:[3, First] []))

let () =
  let open Optimal.Path_demand.Trace in
  let caller = {root = Lam 0; slots = [|Era; Lam 1; App 3; Lam 2; Slot 6; Slot 7;
    Slot 4; Slot 5|]; redexes = []} in
  let run fuel fn arg =
    run [|caller|] ~fuel ~key:0 ~slot:5 ~watch:0
      ~bindings:[2, lazy (Closure fn); 4, arg] ~observe:(fun _ _ -> ()) in
  assert (run 16 (fun _ -> Integer 1) (lazy (assert false)) = Some (Integer 1));
  assert (run 16 Lazy.force (lazy (Integer 42)) = Some (Integer 42));
  assert (run 0 Lazy.force (lazy (Integer 42)) = None);
  let paired = {root = Lam 0; slots = [|
    Era; Lam 1; Case (2, 3); Lam 2; Case (2, 8); Slot 7; Pair 4; Slot 5;
    Lam 5; Lam 6; Era; Num 0; Select 7; Slot 17; Opr (Mul, 13); Era;
    Pair 9; Slot 13; Lam 10; Lam 11; Era; Num 0; Select 12; Slot 27;
    Slot 26; Era; Slot 24; Slot 23|]; redexes = []} in
  let missing = lazy (assert false) in
  let stop = lazy (Constructor (1, missing, missing)) in
  let more head = lazy (Constructor (2, head, missing)) in
  let product left right =
    Optimal.Path_demand.Trace.run [|paired|] ~fuel:100 ~key:0 ~slot:5 ~bindings:[2,left; 4,right]
      ~watch:0 ~observe:(fun _ _ -> ()) in
  assert (product stop missing = Some (Integer 0));
  assert (product (more missing) stop = Some (Integer 0));
  assert (product (more (lazy (Integer 6))) (more (lazy (Integer 7))) = Some (Integer 42))

let () =
  let open Optimal.Path_demand in
  let caller = {root = Lam 3; slots = [|Era; App 1; Tagged (2, 2); Slot 7; Num 42; Era; Era; Slot 3|];
    redexes = [Ref 1, App 0]} in
  let callee = {root = Lam 0; slots = [|Era; Lam 1; Case (2, 2); Slot 5; Pair 3; Slot 3;
    Lam 4; Lam 5; Era; Num 0; Select 6; Slot 12; Slot 11; Era|]; redexes = []} in
  let image = [|caller; callee|] in
  assert (Trace.unique_chain image 0 [1]);
  assert (not (Trace.unique_chain [|{caller with root = Ref 1}; callee|] 0 [1]));
  assert (not (Trace.unique_chain image 0 [1; 1]));
  let observations = ref [] in
  let start () route = observations := route :: !observations in
  let answer = Trace.run ~arguments:[[1], 1, 2, start] image ~fuel:100 ~key:0 ~slot:7
    ~bindings:[] ~watch:(-1) ~observe:(fun _ _ -> ()) in
  assert (answer = Some (Trace.Integer 42));
  assert (!observations = [[2, First]; []])

let () =
  let open Optimal.Path_demand in
  let summary = Runs.create () in
  let start = 9, Second and step = 7, First and field = 7, Second in
  let route count = start :: List.init count (fun _ -> step) in
  Runs.add summary [];
  List.iter (fun count -> Runs.add summary (route count)) [0; 1; 2; 4];
  assert (Runs.needs summary [] && Runs.needs summary (route 2));
  assert (not (Runs.needs summary (route 3)));
  assert (not (Runs.needs summary (route 4)));
  assert (not (Runs.needs summary (route 1 @ [field])));
  Runs.add summary (route 1 @ [field]);
  assert (Runs.needs summary (route 1 @ [field]));
  assert (not (Runs.needs summary (route 2 @ [field])));
  assert (not (Runs.needs summary [start; 8, First]));
  assert (not (Runs.needs summary [start; step; field; step]))

let () =
  let open Optimal.Path_demand in
  let caller = {root = Lam 0; slots = [|Era; Slot 7; Era; App 2; Tagged (2, 4); App 3;
    Num 0; Slot 1; Num 42; Tagged (1, 5); Era; Era|]; redexes = [Ref 1, App 1]} in
  let fold = {root = Lam 0; slots = [|Era; Lam 1; Case (2, 3); Lam 2; Dup (1, 8); Slot 7;
    Pair 4; Slot 5; Lam 5; Lam 6; Era; Slot 16; Select 7; Slot 25; Opr (Add, 9); Slot 22;
    Slot 11; Slot 18; Slot 17; Slot 24; Era; App 11; Slot 15; App 12; Slot 19; Slot 13|];
    redexes = [Ref 1, App 10]} in
  let check ?summarize () =
    let seen = ref [] in
    let start () route = seen := route :: !seen in
    let answer = Trace.run ?summarize ~arguments:[[1], 1, 2, start] [|caller; fold|]
      ~fuel:100 ~key:0 ~slot:1 ~bindings:[] ~watch:(-1) ~observe:(fun _ _ -> ()) in
    answer, !seen in
  let answer, exact = check () in
  assert (answer = Some (Trace.Integer 42));
  let cuts = ref 0 in
  let answer, reduced = check ~summarize:(fun _ -> incr cuts) () in
  assert (answer = Some Trace.Opaque && !cuts = 1);
  assert (List.mem [2, First] reduced && not (List.mem [2, Second] reduced));
  assert (List.for_all (fun route -> List.mem route exact) reduced);
  let transition () = (Transitions.compile [|caller; fold|]).(1) in
  assert (transition () = Some Transitions.{tags = [|2; 0|]; fields = [|1; 0|]});
  let wrapper = {root = Lam 0; slots = [|Era; Lam 1; Slot 10; Lam 2; Slot 8; Slot 11;
    Era; App 4; Slot 4; App 5; Slot 2; Slot 5|]; redexes = [App 3, Ref 1]} in
  let forwarded () = Transitions.forward [|None; transition ()|] wrapper in
  assert (forwarded () = Some Transitions.{tags = [|0; 2|]; fields = [|0; 1|]});
  wrapper.slots.(8) <- Num 0;
  wrapper.slots.(4) <- Era;
  assert (forwarded () = None);
  let reject () =
    assert (Trace.strict_fold [|caller; fold|] 1 (index fold) = None);
    assert (transition () = None) in
  fold.slots.(11) <- Num 0;
  fold.slots.(16) <- Era;
  reject ();
  fold.slots.(11) <- Slot 16;
  fold.slots.(16) <- Slot 11;
  fold.slots.(24) <- Num 0;
  fold.slots.(19) <- Era;
  reject ()

let () =
  let open Optimal.Path_demand.Transitions in
  let distribute = {root = Lam 0; slots = [|
    Era; Lam 1; Dup (1, 24); Slot 5; Pair 3; Slot 3; Lam 4; Lam 7;
    Select 5; Tagged (1, 6); Era; Era; Era; Era; Select 8; Slot 19;
    Era; Era; Pair 12; Slot 15; Slot 49; Case (2, 9); Era; App 10;
    Lam 13; Lam 16; Select 14; Tagged (1, 15); Era; Era; Era; Era;
    Select 17; Slot 37; Case (1, 18); Era; Lam 19; Slot 33; Select 20; Tagged (2, 21);
    Slot 42; Slot 44; Slot 40; Slot 45; Slot 41; Slot 43; Era; App 22;
    Case (2, 2); Slot 20|]; redexes = [Ref 1, App 11; Ref 0, App 23]} in
  let split = {root = Lam 0; slots = [|
    Era; Lam 1; Case (2, 2); Slot 5; Pair 3; Slot 3; Lam 4; Lam 10;
    Select 5; Tagged (2, 6); Era; Era; Pair 7; Era; Tagged (1, 8); Tagged (1, 9);
    Era; Era; Era; Era; Select 11; Slot 25; Case (2, 12); Slot 40;
    Pair 13; Slot 21; Lam 14; Lam 17; Select 15; Tagged (1, 16); Era; Era;
    Era; Era; Select 18; Slot 39; Slot 66; Slot 68; Pair 22; Slot 35;
    Slot 23; Case (2, 19); Era; App 20; Lam 23; Lam 26; Select 24; Tagged (1, 25);
    Era; Era; Era; Era; Select 27; Slot 57; Case (1, 28); Era; Lam 29; Slot 53;
    Select 30; Tagged (2, 31); Slot 67; Slot 69; Pair 32; Era;
    Tagged (2, 33); Tagged (2, 34); Slot 36; Slot 60; Slot 37; Slot 61|];
    redexes = [Ref 1, App 21]} in
  let rule () = (distributions [|distribute; split|]).(0) in
  assert (rule () = Some {splitter = 1; outer = 2; inner = 2; output = 2});
  let swap slots left right =
    let value = slots.(left) in
    slots.(left) <- slots.(right);
    slots.(right) <- value in
  swap split.slots 64 65;
  assert (rule () = None);
  swap split.slots 64 65;
  swap distribute.slots 42 44;
  swap distribute.slots 40 41;
  assert (rule () = None)