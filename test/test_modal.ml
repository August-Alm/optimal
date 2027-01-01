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