import Pine.Preservation

namespace Pine

variable {size next : Nat} {defs : Definitions} {before : Net size} {after : Net next}
    {cut : Cut size next} {extra : Option (Fin size)} {fresh : List (Fin next)}

theorem Commute.signatures {neg pos columns rows} (rule : Commute neg pos columns rows)
    (side : Side) : some (columns side).principal = neg.aux side ∧
      some (rows side).principal = pos.aux side := by
  cases rule <;> cases side <;> exact ⟨rfl, rfl⟩

theorem Local.signatures (rule : Local defs before after cut extra fresh) (side : Side)
    (target : Port next) :
    (cut.left side = some target → target.polarity after.agent = (before.agent cut.neg).aux side) ∧
    (cut.right side = some target → target.polarity after.agent = (before.agent cut.pos).aux side) := by
  cases rule with
  | splice _ left right => simp [left, right]
  | commute comm grid =>
    have signs := comm.signatures side
    constructor
    · rw [grid.left, Option.some.injEq]
      rintro rfl
      simpa [Port.polarity, grid.colAgent] using signs.1
    · rw [grid.right, Option.some.injEq]
      rintro rfl
      simpa [Port.polarity, grid.rowAgent] using signs.2
  | copy nodes fan _ numbers left right =>
    simp [left, right]
    rintro rfl
    simp [Port.polarity, numbers, fan, Agent.principal, Agent.aux]
  | eval result operator _ _ _ literal first second right =>
    cases side <;> simp [first, second, right]
    rintro rfl
    simp [Port.polarity, operator, literal, Agent.principal, Agent.aux]
  | flip operator _ old _ _ new _ _ first second right =>
    cases side <;> simp [first, second, right] <;> rintro rfl <;>
      simp [Port.polarity, old, new, Agent.principal, Agent.aux]
  | dispatch layout neg pos =>
    cases side <;> simp [layout.handlers, layout.result, layout.fields] <;> constructor <;>
      rintro rfl <;> simp [Port.polarity, neg, pos, layout.selector, layout.apply,
        layout.product, Agent.principal, Agent.aux]
  | discard first second _ shape head tail left fst snd =>
    generalize before.agent cut.pos = data at shape ⊢
    cases shape <;> cases side <;> simp [left, fst, snd] <;> rintro rfl <;>
      simp [Port.polarity, head, tail, Agent.principal, Agent.aux]
  | unfold request _ _ _ agent left right =>
    simp [left, right]
    rintro rfl
    simp [Port.polarity, agent]

theorem Step.polarity (step : Step defs before after) {src : Port size} {target : Port next}
    (mapped : step.image src = some target) : target.polarity after.agent = src.polarity before.agent := by
  cases src with
  | main node =>
    obtain ⟨index, kept, rfl⟩ := Option.map_eq_some_iff.mp mapped
    simp [Port.polarity, step.unchanged kept]
  | aux node side =>
    simp only [Step.image, Cut.image] at mapped
    split at mapped
    · subst node
      exact (step.rule.signatures side target).1 mapped
    · split at mapped
      · subst node
        exact (step.rule.signatures side target).2 mapped
      · obtain ⟨index, kept, rfl⟩ := Option.map_eq_some_iff.mp mapped
        simp [Port.polarity, step.unchanged kept]

def PortType.Refines (new old : PortType) : Prop :=
  new.pol = old.pol ∧ (old.mode = .stable → new.mode = .stable)

theorem Step.preservation (step : Step defs before after) {src : Port size} {target : Port next}
    {old : PortType} (mapped : step.image src = some target) (typed : before.typeOf src = some old) :
    ∃ new, after.typeOf target = some new ∧ new.Refines old := by
  unfold Net.typeOf at typed ⊢
  obtain ⟨pol, sign, rfl⟩ := Option.map_eq_some_iff.mp typed
  rw [step.polarity mapped, sign, Option.map_some]
  refine ⟨_, rfl, rfl, ?_⟩
  by_cases stable : before.Stable src
  · simp [step.stable mapped stable]
  · simp [stable]

/-- Follow one interface port through a sequence of graph replacements. -/
inductive Reduces (defs : Definitions) : {n m : Nat} → Net n → Port n → Net m → Port m → Prop where
  | refl {count : Nat} {net : Net count} {port} : Reduces defs net port net port
  | tail {initial current final : Nat} {middle : Net current} {last : Net final}
      {start : Net initial} {src dst target} :
      Reduces defs start src middle dst → (step : Step defs middle last) →
      step.image dst = some target → Reduces defs start src last target

variable {src : Port size} {target : Port next}

theorem Reduces.offers (steps : Reduces defs before src after target) {val : Value}
    (proof : Offers before src val) : Offers after target val := by
  induction steps with
  | refl => exact proof
  | tail _ step mapped ih => exact step.offers mapped (ih proof)

theorem Reduces.preservation (steps : Reduces defs before src after target) {old : PortType}
    (typed : before.typeOf src = some old) :
    ∃ new, after.typeOf target = some new ∧ new.Refines old := by
  induction steps with
  | refl => exact ⟨old, typed, rfl, id⟩
  | tail _ step mapped ih =>
    obtain ⟨mid, midType, sign, stable⟩ := ih typed
    obtain ⟨new, newType, sign', stable'⟩ := step.preservation mapped midType
    exact ⟨new, newType, sign'.trans sign, stable' ∘ stable⟩

end Pine
