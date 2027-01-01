import Pine.Switch

namespace Pine.Labels

variable {size mid next : Nat} {defs : Definitions} {net : Net size} {middle : Net mid}
  {after : Net next} {label : Nat}

private theorem survives (step : Step defs net middle) (node : Fin size)
    (neg : net.agent node ≠ net.agent step.cut.neg)
    (pos : net.agent node ≠ net.agent step.cut.pos)
    (literal : ∀ word, net.agent node ≠ .num word) : ∃ index, step.keep node = some index := by
  rcases step.keep_or_removed node with kept | left | right | extra
  · exact kept
  · exact False.elim (neg (congrArg net.agent left))
  · exact False.elim (pos (congrArg net.agent right))
  · obtain ⟨word, eq⟩ := (step.extra_operand extra).1
    exact False.elim (literal word eq)

theorem select_delivery (supply : Step defs net middle) (splice : Step defs middle after)
    (fan : net.agent supply.cut.neg = .dup label) (pair : net.agent supply.cut.pos = .pair 0)
    {selector consumer : Fin size} (select : net.agent selector = .select)
    (caseAgent : net.agent consumer = .case2) (side : Side) (word : Word)
    (input : net.peer (.main selector) = some (.aux supply.cut.neg side))
    (output : net.peer (.aux selector (arm word)) = some (.main consumer))
    (same : supply.keep selector = some splice.cut.neg) :
    ∃ current final row copied,
      supply.keep consumer = some current ∧ splice.keep current = some final ∧
      after.agent final = .case2 ∧
      supply.image (.aux supply.cut.pos (arm word)) = some (.main row) ∧
      splice.keep row = some copied ∧ after.agent copied = .dup label ∧
      after.peer (.main final) = some (.aux copied side) := by
  obtain ⟨cols, rows, left, right, products, fans, crossing, _⟩ := supply.pair_routes fan pair
  have mapped : supply.image (.aux supply.cut.neg side) = some (.main (cols side)) := by
    simp [Step.image, Cut.image, left]
  have enter := (supply.wiring (supply.main_image same) _).mpr ⟨_, .wire input, mapped⟩
  have aligned : splice.cut.pos = cols side := by
    have eq := splice.active.2.symm.trans enter
    simpa using eq
  have selectorAgent := (supply.unchanged same).trans select
  have product : middle.agent splice.cut.pos = .pair 0 := by rw [aligned, products]
  obtain ⟨current, first⟩ := survives supply consumer (by simp [caseAgent, fan])
    (by simp [caseAgent, pair]) (by simp [caseAgent])
  have activeCase := (supply.unchanged first).trans caseAgent
  obtain ⟨final, second⟩ := survives splice current (by simp [activeCase, selectorAgent])
    (by simp [activeCase, product]) (by simp [activeCase])
  obtain ⟨copied, keep⟩ := survives splice (rows (arm word)) (by simp [fans, selectorAgent])
    (by simp [fans, product]) (by simp [fans])
  have out := (supply.wiring (supply.aux_image same (arm word)) _).mpr
    ⟨_, .wire output, supply.main_image first⟩
  have field : middle.peer (.aux splice.cut.pos (arm word)) = some (.aux (rows (arm word)) side) := by
    rw [aligned, crossing]
  exact ⟨current, final, rows (arm word), copied, first, second,
    (splice.unchanged second).trans activeCase,
    (by simp [Step.image, Cut.image, Ne.symm supply.active_distinct, right]), keep,
    (splice.unchanged keep).trans (fans _), delayed_arm splice word selectorAgent product out field
      (splice.main_image second) (splice.aux_image keep side)⟩

theorem select_walk (supply : Step defs net middle) (splice : Step defs middle after)
    (fan : net.agent supply.cut.neg = .dup label) (pair : net.agent supply.cut.pos = .pair 0)
    {selector consumer : Fin size} (select : net.agent selector = .select)
    (caseAgent : net.agent consumer = .case2) (side : Side) (word : Word)
    (input : net.peer (.main selector) = some (.aux supply.cut.neg side))
    (output : net.peer (.aux selector (arm word)) = some (.main consumer))
    (same : supply.keep selector = some splice.cut.neg)
    {src : Port size} {current : Port mid} {target : Port next}
    (chosen : net.peer (.aux supply.cut.pos (arm word)) = some src)
    (first : supply.image src = some current) (second : splice.image current = some target) :
    ∃ final, Retained defs net consumer after final ∧
      ∀ choices, walk after 1 (.main final) choices = some (target, push choices label side) := by
  obtain ⟨intermediate, final, row, copied, keepCase, keepFinal, _, mapped, keepFan, agent, edge⟩ :=
    select_delivery supply splice fan pair select caseAgent side word input output same
  have original := (supply.wiring mapped _).mpr ⟨_, .wire chosen, first⟩
  have delivered := (splice.wiring (splice.main_image keepFan) _).mpr ⟨_, .wire original, second⟩
  refine ⟨final, .step (.step .refl supply keepCase) splice keepFinal, ?_⟩
  intro choices
  simp [walk, edge, agent, delivered]

theorem case_after_fan (supply : Step defs net middle) (dispatch : Step defs middle after)
    {consumer : Fin size} (caseAgent : net.agent consumer = .case2)
    (fan : net.agent supply.cut.neg = .dup label) (side chosen : Side)
    (input : net.peer (.main consumer) = some (.aux supply.cut.neg side))
    (pair : net.agent supply.cut.pos = .pair chosen.tag)
    (same : supply.keep consumer = some dispatch.cut.neg) :
    ∃ layout : Dispatch after dispatch.cut chosen,
      dispatch.image (.aux dispatch.cut.neg .second) = some (.aux layout.call .second) ∧
      ∀ field, ∃ row final,
        supply.image (.aux supply.cut.pos field) = some (.main row) ∧
        dispatch.keep row = some final ∧ after.agent final = .dup label ∧
        after.peer (.aux layout.payload field) = some (.aux final side) := by
  obtain ⟨cols, rows, left, right, products, fans, crossing, _⟩ := supply.pair_routes fan pair
  have mapped : supply.image (.aux supply.cut.neg side) = some (.main (cols side)) := by
    simp [Step.image, Cut.image, left]
  have enter := (supply.wiring (supply.main_image same) _).mpr ⟨_, .wire input, mapped⟩
  have aligned : dispatch.cut.pos = cols side := by
    simpa using dispatch.active.2.symm.trans enter
  have activeCase := (supply.unchanged same).trans caseAgent
  have product : middle.agent dispatch.cut.pos = .pair chosen.tag := by rw [aligned, products]
  obtain ⟨layout⟩ := dispatch.rule.case_layout activeCase product
  refine ⟨layout, by simp [Step.image, Cut.image, layout.result], ?_⟩
  intro field
  obtain ⟨final, keep⟩ := survives dispatch (rows field) (by simp [fans, activeCase])
    (by simp [fans, product]) (by simp [fans])
  have payload : dispatch.image (.aux dispatch.cut.pos field) = some (.aux layout.payload field) := by
    simp [Step.image, Cut.image, Ne.symm dispatch.active_distinct, layout.fields]
  have source : middle.peer (.aux dispatch.cut.pos field) = some (.aux (rows field) side) := by
    rw [aligned, crossing]
  exact ⟨rows field, final, (by simp [Step.image, Cut.image, Ne.symm supply.active_distinct, right]),
    keep, (dispatch.unchanged keep).trans (fans field),
    (dispatch.wiring payload _).mpr ⟨_, .wire source, dispatch.aux_image keep side⟩⟩

end Pine.Labels
