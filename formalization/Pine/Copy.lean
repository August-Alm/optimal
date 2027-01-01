import Pine.Interaction

namespace Pine.Local

variable {size next : Nat} {defs : Definitions} {before : Net size} {after : Net next}
    {cut : Cut size next} {extra : Option (Fin size)} {fresh : List (Fin next)}
    {label tag : Nat} {word : Word}

theorem number (rule : Local defs before after cut extra fresh)
    (fan : before.agent cut.neg = .dup label) (num : before.agent cut.pos = .num word)
    (side : Side) : ∃ node, cut.left side = some (.main node) ∧ after.agent node = .num word := by
  cases rule with
  | splice annihilate =>
    unfold Cut.split at annihilate
    rw [fan, num] at annihilate
    cases annihilate
  | commute commute => rw [fan, num] at commute; cases commute
  | copy nodes _ literal agents sockets =>
    exact ⟨nodes side, sockets side, (agents side).trans (literal.symm.trans num)⟩
  | eval _ operator => rw [fan] at operator; cases operator
  | flip _ _ operator => rw [fan] at operator; cases operator
  | dispatch _ neg | discard _ _ neg => rw [fan] at neg; cases neg
  | unfold _ _ ref => rw [num] at ref; cases ref

theorem pair (rule : Local defs before after cut extra fresh)
    (fan : before.agent cut.neg = .dup label) (data : before.agent cut.pos = .pair tag) :
    Nonempty (Square after cut (fun _ => .pair tag) (fun _ => .dup label)) := by
  cases rule with
  | splice annihilate =>
    unfold Cut.split at annihilate
    rw [fan, data] at annihilate
    cases annihilate
  | commute commute grid =>
    rw [fan, data] at commute
    cases commute
    exact ⟨grid⟩
  | copy _ _ literal => rw [data] at literal; cases literal
  | eval _ operator => rw [fan] at operator; cases operator
  | flip _ _ operator => rw [fan] at operator; cases operator
  | dispatch _ neg | discard _ _ neg => rw [fan] at neg; cases neg
  | unfold _ _ ref => rw [data] at ref; cases ref

theorem square_offers {left right : Value}
    (grid : Square after cut (fun _ => .pair tag) (fun _ => .dup label))
    (fst : Receives after (.main (grid.row .first)) left)
    (snd : Receives after (.main (grid.row .second)) right) (side : Side) :
    Offers after (.main (grid.col side)) (.pair tag left right) := by
  obtain ⟨_, firstWire, firstProof⟩ := fst
  obtain ⟨_, secondWire, secondProof⟩ := snd
  exact .pair (grid.colAgent side)
    (grid.cross side .first) (.dup side (grid.rowAgent .first) firstWire firstProof)
    (grid.cross side .second) (.dup side (grid.rowAgent .second) secondWire secondProof)

end Pine.Local
