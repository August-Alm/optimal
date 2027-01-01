import Pine.Operational

namespace Pine

variable {size next : Nat} {defs : Definitions} {before : Net size} {after : Net next}
    {cut : Cut size next} {extra : Option (Fin size)} {fresh : List (Fin next)}
    {chosen : Side} {fst snd : Value} {Site : Type} {expose : Site → Option (Layer Site)}
    {root : Site}

def Direct.case2 (expose : Site → Option (Layer Site)) (root : Site) : Option (Side × Site × Site) :=
  match expose root with
  | some (.pair 1 left right) => some (.first, left, right)
  | some (.pair 2 left right) => some (.second, left, right)
  | _ => none

theorem Represents.case2 (repr : Represents expose root (.pair chosen.tag fst snd)) :
    ∃ left right, Direct.case2 expose root = some (chosen, left, right) ∧
      Represents expose left fst ∧ Represents expose right snd := by
  cases repr with
  | pair found left right =>
    exact ⟨_, _, by cases chosen <;> simp [Direct.case2, found, Side.tag], left, right⟩

theorem Local.case_layout (rule : Local defs before after cut extra fresh)
    (consumer : before.agent cut.neg = .case2) (data : before.agent cut.pos = .pair chosen.tag) :
    Nonempty (Dispatch after cut chosen) := by
  cases rule with
  | splice split => unfold Cut.split at split; rw [consumer] at split; cases split
  | commute comm => rw [consumer] at comm; cases comm
  | copy _ neg | eval _ neg | flip _ _ neg | discard _ _ neg => rw [consumer] at neg; cases neg
  | unfold _ _ ref => rw [data] at ref; cases ref
  | @dispatch branch layout _ tag =>
    rw [data] at tag
    have same : branch = chosen := by cases branch <;> cases chosen <;> simp_all [Side.tag]
    subst branch
    exact ⟨layout⟩

theorem Step.direct_case (step : Step defs before after)
    (consumer : before.agent step.cut.neg = .case2)
    (input : Offers before (.main step.cut.pos) (.pair chosen.tag fst snd))
    (repr : Represents expose root (.pair chosen.tag fst snd)) :
    ∃ (layout : Dispatch after step.cut chosen) (left right : Site),
      Direct.case2 expose root = some (chosen, left, right) ∧
      Represents expose left fst ∧ Represents expose right snd ∧
      Receives after (.aux layout.call .first) (.pair 0 fst snd) ∧
      step.image (.aux step.cut.neg .second) = some (.aux layout.call .second) := by
  obtain ⟨left, right, read, first, second⟩ := repr.case2
  cases input with
  | pair data wireL proofL wireR proofR =>
    obtain ⟨layout⟩ := step.rule.case_layout consumer data
    have fields (side : Side) : step.image (.aux step.cut.pos side) = some (.aux layout.payload side) := by
      simp [image, Cut.image, Ne.symm step.active_distinct, layout.fields]
    obtain ⟨_, newL, fstProof⟩ := step.receives (fields .first) ⟨_, wireL, proofL⟩
    obtain ⟨_, newR, sndProof⟩ := step.receives (fields .second) ⟨_, wireR, proofR⟩
    exact ⟨layout, left, right, read, first, second,
      ⟨_, layout.argument, .pair layout.product newL fstProof newR sndProof⟩,
      by simp [image, Cut.image, layout.result]⟩

variable {src dst : Port size} {target out : Port next}

theorem Step.splice_wire (step : Step defs before after) (split : step.cut.split before)
    (side : Side) (neg : before.peer (.aux step.cut.neg side) = some src)
    (pos : before.peer (.aux step.cut.pos side) = some dst)
    (source : step.image src = some target) (dest : step.image dst = some out) :
    after.peer target = some out :=
  (step.wiring source out).mpr ⟨dst, .across split (.inl ⟨rfl, rfl⟩)
    (before.reciprocal neg) (.wire pos), dest⟩

theorem Step.select_handlers {initial : Nat} {prior : Cut initial size}
    (layout : Dispatch before prior chosen) (step : Step defs before after)
    (select : step.cut.neg = layout.split) (handlers : before.agent step.cut.pos = .pair 0)
    (take : before.peer (.aux step.cut.pos chosen) = some src)
    (skip : before.peer (.aux step.cut.pos chosen.other) = some dst)
    {call unused : Fin next} (keepCall : step.keep layout.call = some call)
    (keepUnused : step.keep layout.unused = some unused)
    (source : step.image src = some target) (dest : step.image dst = some out) :
    after.agent call = .app ∧ after.peer (.main call) = some target ∧
    after.agent unused = .erase ∧ after.peer (.main unused) = some out := by
  have split : step.cut.split before := by
    unfold Cut.split
    rw [select, layout.selector, handlers]
    exact .fields
  exact ⟨(step.unchanged keepCall).trans layout.apply,
    step.splice_wire split chosen (by rw [select]; exact layout.handler) take
      (step.main_image keepCall) source,
    (step.unchanged keepUnused).trans layout.discard,
    step.splice_wire split chosen.other (by rw [select]; exact layout.skip) skip
      (step.main_image keepUnused) dest⟩

theorem Step.beta_delivery (step : Step defs before after)
    (call : before.agent step.cut.neg = .app) (handler : before.agent step.cut.pos = .lam)
    {argument binder caller body : Port size} {payload sink result value : Port next}
    (arg : before.peer (.aux step.cut.neg .first) = some argument)
    (bind : before.peer (.aux step.cut.pos .first) = some binder)
    (returnTo : before.peer (.aux step.cut.neg .second) = some caller)
    (produces : before.peer (.aux step.cut.pos .second) = some body)
    (argMap : step.image argument = some payload) (bindMap : step.image binder = some sink)
    (callerMap : step.image caller = some result) (bodyMap : step.image body = some value) :
    after.peer sink = some payload ∧ after.peer result = some value := by
  have split : step.cut.split before := by
    unfold Cut.split
    rw [call, handler]
    exact .beta
  exact ⟨after.reciprocal (step.splice_wire split .first arg bind argMap bindMap),
    step.splice_wire split .second returnTo produces callerMap bodyMap⟩

theorem Step.direct_fields (step : Step defs before after)
    (select : before.agent step.cut.neg = .select)
    (input : Offers before (.main step.cut.pos) (.pair 0 fst snd))
    (repr : Represents expose root (.pair chosen.tag fst snd))
    (sinks : Side → Port size) (outputs : Side → Port next)
    (connected : ∀ side, before.peer (.aux step.cut.neg side) = some (sinks side))
    (mapped : ∀ side, step.image (sinks side) = some (outputs side)) :
    ∃ left right, Direct.case2 expose root = some (chosen, left, right) ∧
      (Represents expose left fst ∧ Receives after (outputs .first) fst) ∧
      (Represents expose right snd ∧ Receives after (outputs .second) snd) := by
  obtain ⟨left, right, read, first, second⟩ := repr.case2
  cases input with
  | pair product wireL proofL wireR proofR =>
    have split : step.cut.split before := by
      unfold Cut.split
      rw [select, product]
      exact .fields
    have deliver (side : Side) {field : Port size} {val : Value}
        (wire : before.peer (.aux step.cut.pos side) = some field) (offer : Offers before field val) :
        Receives after (outputs side) val := by
      have forward : ∃ index, step.keep field.node = some index := by
        rcases step.keep_or_removed field.node with kept | neg | pos | extra
        · exact kept
        · cases offer with
          | num data | pair data | dup _ data =>
            simp [Port.node] at neg
            rw [neg, select] at data
            contradiction
        · cases field with
          | main =>
            simp [Port.node] at pos
            rw [pos] at wire
            cases (before.reciprocal wire).symm.trans (before.reciprocal step.active.2)
          | aux node fieldSide =>
            have sign := offer.positive
            simp [Port.node] at pos
            simp [Port.polarity, pos, product, Agent.aux] at sign
        · have act := step.rule
          rw [extra] at act
          generalize step.fresh = nodes at act
          cases act with
          | eval _ operator => rw [select] at operator; contradiction
      obtain ⟨index, kept⟩ := forward
      have image : step.image field = some (field.atNode index) := by
        cases field with
        | main => exact step.main_image kept
        | aux _ portSide => exact step.aux_image kept portSide
      exact ⟨_, step.splice_wire split side (connected side) wire (mapped side) image,
        step.offers image offer⟩
    exact ⟨left, right, read, ⟨first, deliver .first wireL proofL⟩,
      ⟨second, deliver .second wireR proofR⟩⟩

theorem Local.erase_ref (rule : Local defs before after cut extra fresh)
    (eraser : before.agent cut.neg = .erase) {key : Nat} (ref : before.agent cut.pos = .ref key) :
    fresh = [] ∧ extra = none := by
  cases rule with
  | splice => exact ⟨rfl, rfl⟩
  | commute comm => rw [eraser] at comm; cases comm
  | copy _ neg | eval _ neg | flip _ _ neg | dispatch _ neg => rw [eraser] at neg; cases neg
  | discard _ _ _ shape => rw [ref] at shape; cases shape
  | unfold _ _ _ _ _ _ _ demand => exact False.elim (demand eraser)

theorem Local.erase_lam (rule : Local defs before after cut extra fresh)
    (eraser : before.agent cut.neg = .erase) (handler : before.agent cut.pos = .lam) :
    ∃ binder body, cut.right .first = some (.main binder) ∧ after.agent binder = .void ∧
      cut.right .second = some (.main body) ∧ after.agent body = .erase := by
  cases rule with
  | splice split => unfold Cut.split at split; rw [eraser, handler] at split; cases split
  | commute comm => rw [eraser] at comm; cases comm
  | copy _ neg | eval _ neg | flip _ _ neg | dispatch _ neg => rw [eraser] at neg; cases neg
  | discard binder body _ shape head tail _ fst snd =>
    rw [handler] at shape
    cases shape
    exact ⟨binder, body, fst, head, snd, tail⟩
  | unfold _ _ _ _ _ _ _ demand => exact False.elim (demand eraser)

end Pine
