import Pine.Copy

namespace Pine.Step

variable {size next : Nat} {defs : Definitions} {before : Net size} {after : Net next}
    (step : Step defs before after) {node : Fin size} {index : Fin next}
    {src dst : Port size} {target : Port next} {val : Value}

abbrev image (port : Port size) := step.cut.image step.keep port

theorem main_image (kept : step.keep node = some index) :
    step.image (.main node) = some (.main index) := by
  simp [image, Cut.image, kept]

theorem aux_image (kept : step.keep node = some index) (side : Side) :
    step.image (.aux node side) = some (.aux index side) := by
  have retained := mt (step.removed node).mpr (by simp [kept])
  simp only [not_or] at retained
  simp [image, Cut.image, retained.1, retained.2.1, kept]

theorem active_distinct : step.cut.neg ≠ step.cut.pos := by
  intro same
  have wire := step.active.2
  rw [same] at wire
  exact before.no_self_wire _ wire

theorem extra_operand (extra : step.extra = some node) :
    (∃ word, before.agent node = .num word) ∧
    before.peer (.aux step.cut.neg .first) = some (.main node) ∧ step.cut.left .first = none := by
  have action := step.rule
  rw [extra] at action
  generalize step.fresh = fresh at action
  cases action with
  | eval _ _ _ wire number _ gone _ _ => exact ⟨⟨_, number⟩, wire, gone⟩

theorem keep_or_removed (node : Fin size) :
    (∃ index, step.keep node = some index) ∨ node = step.cut.neg ∨ node = step.cut.pos ∨ step.extra = some node := by
  cases kept : step.keep node with
  | none => exact .inr ((step.removed node).mp kept)
  | some index => exact .inl ⟨index, rfl⟩

def Forward (src : Port size) (val : Value) : Prop :=
  ∃ target, step.image src = some target ∧ Offers after target val

private inductive Moved (step : Step defs before after) : Port size → Value → Prop where
  | forward {port value} : step.Forward port value → Moved step port value
  | principal {value} : (∀ label, before.agent step.cut.neg = .dup label →
      ∀ side, step.Forward (.aux step.cut.neg side) value) →
      Moved step (.main step.cut.pos) value
  | operand {input value} : step.extra = some input → Moved step (.main input) value

private theorem Moved.receive (moved : Moved step src val) (wire : before.peer dst = some src)
    (survives : step.image dst = some target) : Receives after target val := by
  cases moved with
  | forward result =>
    obtain ⟨out, mapped, evidence⟩ := result
    exact ⟨out, (step.wiring survives out).mpr ⟨_, .wire wire, mapped⟩, evidence⟩
  | principal =>
    have same := (before.reciprocal wire).symm.trans (before.reciprocal step.active.2)
    have gone := (step.removed step.cut.neg).mpr (.inl rfl)
    simp [Option.some.inj same, image, Cut.image, gone] at survives
  | operand extra =>
    obtain ⟨_, link, gone⟩ := step.extra_operand extra
    have same := (before.reciprocal wire).symm.trans (before.reciprocal link)
    simp [Option.some.inj same, image, Cut.image, gone] at survives

private theorem Moved.duplicate (moved : Moved step (.main step.cut.pos) val)
    {label} (fan : before.agent step.cut.neg = .dup label) (side : Side) :
    step.Forward (.aux step.cut.neg side) val := by
  cases moved with
  | forward result =>
    obtain ⟨_, mapped, _⟩ := result
    have gone := (step.removed step.cut.pos).mpr (.inr (.inl rfl))
    simp [image, Cut.image, gone] at mapped
  | principal copies => exact copies label fan side
  | operand extra =>
    have link := (step.extra_operand extra).2.1
    have same := (before.reciprocal link).symm.trans (before.reciprocal step.active.2)
    cases same

private theorem moved (proof : Offers before src val) : Moved step src val := by
  induction proof with
  | @num node word agent =>
    rcases step.keep_or_removed node with ⟨index, kept⟩ | rfl | rfl | extra
    · exact .forward ⟨_, step.main_image kept, .num ((step.unchanged kept).trans agent)⟩
    · have neg := step.active.1
      simp [agent, Agent.principal] at neg
    · apply Moved.principal
      intro label fan side
      obtain ⟨copy, socket, literal⟩ := step.rule.number fan agent side
      exact ⟨.main copy, by simp [image, Cut.image, socket], .num literal⟩
    · exact .operand extra
  | @pair node tag left right fst snd agent firstWire _ secondWire _ firstIH secondIH =>
    rcases step.keep_or_removed node with ⟨index, kept⟩ | rfl | rfl | extra
    · obtain ⟨_, wireL, proofL⟩ := firstIH.receive step firstWire (step.aux_image kept .first)
      obtain ⟨_, wireR, proofR⟩ := secondIH.receive step secondWire (step.aux_image kept .second)
      exact .forward ⟨_, step.main_image kept,
        .pair ((step.unchanged kept).trans agent) wireL proofL wireR proofR⟩
    · have neg := step.active.1
      simp [agent, Agent.principal] at neg
    · apply Moved.principal
      intro label fan side
      obtain ⟨grid⟩ := step.rule.pair fan agent
      refine ⟨.main (grid.col side), by simp [image, Cut.image, grid.left], ?_⟩
      apply Local.square_offers grid _ _ side
      · apply firstIH.receive step firstWire
        simp [image, Cut.image, Ne.symm step.active_distinct, grid.right]
      · apply secondIH.receive step secondWire
        simp [image, Cut.image, Ne.symm step.active_distinct, grid.right]
    · obtain ⟨⟨_, number⟩, _⟩ := step.extra_operand extra
      rw [agent] at number
      cases number
  | @dup node label input value side fan wire _ ih =>
    rcases step.keep_or_removed node with ⟨index, kept⟩ | rfl | rfl | extra
    · obtain ⟨_, connected, evidence⟩ := ih.receive step wire (step.main_image kept)
      exact .forward ⟨_, step.aux_image kept side,
        .dup side ((step.unchanged kept).trans fan) connected evidence⟩
    · rw [step.active.2] at wire
      cases wire
      exact .forward (ih.duplicate step fan side)
    · obtain ⟨pol, neg, pos⟩ := before.opposite step.active.2
      have negative := step.active.1
      cases pol <;> simp_all [Port.polarity, Polarity.dual, Agent.principal]
    · obtain ⟨⟨_, number⟩, _⟩ := step.extra_operand extra
      rw [fan] at number
      cases number

theorem offers (residual : step.image src = some target) (proof : Offers before src val) :
    Offers after target val := by
  cases step.moved proof with
  | forward result =>
    obtain ⟨_, mapped, evidence⟩ := result
    rw [residual] at mapped
    cases mapped
    exact evidence
  | principal =>
    have gone := (step.removed step.cut.pos).mpr (.inr (.inl rfl))
    simp [image, Cut.image, gone] at residual
  | operand extra =>
    have gone := (step.removed _).mpr (.inr (.inr extra))
    simp [image, Cut.image, gone] at residual

theorem receives (residual : step.image dst = some target) (proof : Receives before dst val) :
    Receives after target val := by
  obtain ⟨_, wire, evidence⟩ := proof
  exact (step.moved evidence).receive step wire residual

theorem stable (residual : step.image src = some target) (proof : before.Stable src) :
    after.Stable target := by
  obtain ⟨value, given | taken⟩ := proof
  · exact ⟨value, .inl (step.offers residual given)⟩
  · exact ⟨value, .inr (step.receives residual taken)⟩

end Pine.Step
