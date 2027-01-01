import Pine.Copy

namespace Pine

variable {size next : Nat} {defs : Definitions} {before : Net size} {after : Net next}

theorem Step.pair_routes (step : Step defs before after) {label tag : Nat}
    (fan : before.agent step.cut.neg = .dup label)
    (pair : before.agent step.cut.pos = .pair tag) :
    ∃ columns rows : Side → Fin next,
      (∀ side, step.cut.left side = some (.main (columns side))) ∧
      (∀ field, step.cut.right field = some (.main (rows field))) ∧
      (∀ side, after.agent (columns side) = .pair tag) ∧
      (∀ field, after.agent (rows field) = .dup label) ∧
      (∀ side field, after.peer (.aux (columns side) field) = some (.aux (rows field) side)) ∧
      (∀ side other, columns side = columns other → side = other) ∧
      (∀ field other, rows field = rows other → field = other) := by
  obtain ⟨grid⟩ := step.rule.pair fan pair
  refine ⟨grid.col, grid.row, grid.left, grid.right, grid.colAgent, grid.rowAgent, grid.cross, ?_, ?_⟩
  · intro side other equal
    have edge := grid.cross side .first
    rw [equal, grid.cross] at edge
    cases edge
    rfl
  · intro field other equal
    have edge := after.reciprocal (grid.cross .first field)
    rw [equal, after.reciprocal (grid.cross .first other)] at edge
    cases edge
    rfl

inductive Retained (defs : Definitions) : {size : Nat} → Net size → Fin size →
    {next : Nat} → Net next → Fin next → Prop where
    | refl {size : Nat} {net : Net size} {node : Fin size} : Retained defs net node net node
    | step {size mid next : Nat} {source : Net size} {middle : Net mid} {target : Net next}
      {node : Fin size} {current : Fin mid} {final : Fin next} (previous : Retained defs source node middle current)
      (rewrite : Step defs middle target) (kept : rewrite.keep current = some final) :
      Retained defs source node target final

theorem Retained.agent {node : Fin size} {final : Fin next}
    (route : Retained defs before node after final) : after.agent final = before.agent node := by
  induction route with
  | refl => rfl
  | step _ rewrite kept ih => exact (rewrite.unchanged kept).trans ih

theorem Step.no_reuse (step : Step defs before after) {node : Fin size} {target : Fin next}
    (kept : step.keep node = some target) :
    node ≠ step.cut.neg ∧ node ≠ step.cut.pos ∧ target ∉ step.fresh := by
  have live : step.keep node ≠ none := by simp [kept]
  exact ⟨fun eq => live ((step.removed node).mpr (.inl eq)),
    fun eq => live ((step.removed node).mpr (.inr (.inl eq))),
    fun fresh => (step.partition target).mp fresh ⟨node, kept⟩⟩

end Pine
