import Pine.Observation

namespace Pine

namespace Direct

variable {Site : Type}

structure Pending where
  op : Op
  flipped : Bool
  saved : Word

def start (expose : Site → Option (Layer Site)) (op : Op) (flipped : Bool)
    (left : Site) : Option Pending := do
  let some (.num first) := expose left | none
  return ⟨op, flipped, first⟩

def Pending.resume (pending : Pending) (expose : Site → Option (Layer Site))
    (right : Site) : Option Word := do
  let some (.num second) := expose right | none
  return pending.op.apply pending.flipped pending.saved second

def eval (expose : Site → Option (Layer Site)) (op : Op) (flipped : Bool)
    (left right : Site) : Option Word := do
  let pending ← start expose op flipped left
  pending.resume expose right

theorem numeric {expose : Site → Option (Layer Site)} {left right : Site}
    {first second : Word} (op : Op) (flipped : Bool)
    (lhs : Represents expose left (.num first)) (rhs : Represents expose right (.num second)) :
    eval expose op flipped left right = some (op.apply flipped first second) := by
  cases lhs with
  | num readLeft =>
    cases rhs with
    | num readRight => simp [eval, start, Pending.resume, readLeft, readRight]

end Direct

variable {size next : Nat} {defs : Definitions} {before : Net size} {after : Net next}
    {cut : Cut size next} {extra : Option (Fin size)} {fresh : List (Fin next)}
    {op : Op} {flipped : Bool} {first second : Word} {operand : Fin size}
    {Site : Type} {expose : Site → Option (Layer Site)} {left right : Site}

theorem Local.eval_result (rule : Local defs before after cut extra fresh)
    (operator : before.agent cut.neg = .opr op flipped) (literal : before.agent cut.pos = .num first)
    (wire : before.peer (.aux cut.neg .first) = some (.main operand))
    (other : before.agent operand = .num second) :
    ∃ result, cut.left .second = some (.main result) ∧
      after.agent result = .num (op.apply flipped first second) := by
  cases rule with
  | splice annihilate =>
    unfold Cut.split at annihilate
    rw [operator, literal] at annihilate
    cases annihilate
  | commute commute => rw [operator, literal] at commute; cases commute
  | copy _ fan => rw [operator] at fan; cases fan
  | eval result action value connected arg output _ socket =>
    rw [operator] at action
    rw [literal] at value
    rw [wire] at connected
    cases action
    cases value
    cases connected
    rw [other] at arg
    cases arg
    exact ⟨result, socket, output⟩
  | flip _ _ _ _ pending => exact False.elim (pending operand second wire other)
  | dispatch _ neg | discard _ _ neg => rw [operator] at neg; cases neg
  | unfold _ _ ref => rw [literal] at ref; cases ref

theorem Step.direct_eval (step : Step defs before after)
    (operator : before.agent step.cut.neg = .opr op flipped)
    (literal : before.agent step.cut.pos = .num first)
    (wire : before.peer (.aux step.cut.neg .first) = some (.main operand))
    (other : before.agent operand = .num second)
    (lhs : Represents expose left (.num first)) (rhs : Represents expose right (.num second)) :
    ∃ word result, Direct.eval expose op flipped left right = some word ∧
      step.image (.aux step.cut.neg .second) = some (.main result) ∧
      after.agent result = .num word ∧
      ∀ {count : Nat} {later : Net count} {target : Port count},
        Reduces defs after (.main result) later target → Offers later target (.num word) := by
  obtain ⟨result, socket, output⟩ := step.rule.eval_result operator literal wire other
  exact ⟨_, result, Direct.numeric op flipped lhs rhs, by simp [image, Cut.image, socket],
    output, fun steps => steps.offers (.num output)⟩

def Direct.Pending.Matches (pending : Direct.Pending) (net : Net size) (node : Fin size) : Prop :=
  net.agent node = .opr pending.op (!pending.flipped) ∧
    ∃ saved, net.peer (.aux node .first) = some (.main saved) ∧ net.agent saved = .num pending.saved

theorem Local.flip_result (rule : Local defs before after cut extra fresh)
    (operator : before.agent cut.neg = .opr op flipped) (literal : before.agent cut.pos = .num first)
    (waiting : ∀ node word, before.peer (.aux cut.neg .first) = some (.main node) →
      before.agent node ≠ .num word) :
    ∃ request, cut.left .first = some (.main request) ∧
      cut.left .second = some (.aux request .second) ∧
      Direct.Pending.Matches ⟨op, flipped, first⟩ after request := by
  cases rule with
  | splice annihilate =>
    unfold Cut.split at annihilate
    rw [operator, literal] at annihilate
    cases annihilate
  | commute commute => rw [operator, literal] at commute; cases commute
  | copy _ fan => rw [operator] at fan; cases fan
  | eval _ _ _ wire other => exact False.elim (waiting _ _ wire other)
  | flip request saved action value _ newOp stored wire input output =>
    rw [operator] at action
    rw [literal] at value
    cases action
    cases value
    exact ⟨request, input, output, newOp, saved, wire, stored⟩
  | dispatch _ neg | discard _ _ neg => rw [operator] at neg; cases neg
  | unfold _ _ ref => rw [literal] at ref; cases ref

theorem Step.direct_flip (step : Step defs before after)
    (operator : before.agent step.cut.neg = .opr op flipped)
    (literal : before.agent step.cut.pos = .num first)
    (waiting : ∀ node word, before.peer (.aux step.cut.neg .first) = some (.main node) →
      before.agent node ≠ .num word) (lhs : Represents expose left (.num first)) :
    ∃ pending request, Direct.start expose op flipped left = some pending ∧
      step.image (.aux step.cut.neg .first) = some (.main request) ∧
      step.image (.aux step.cut.neg .second) = some (.aux request .second) ∧
      pending.Matches after request := by
  obtain ⟨request, input, output, matchesNet⟩ := step.rule.flip_result operator literal waiting
  cases lhs with
  | num found =>
    exact ⟨⟨op, flipped, first⟩, request, by simp [Direct.start, found],
      by simp [image, Cut.image, input], by simp [image, Cut.image, output], matchesNet⟩

theorem Step.pending_kept (step : Step defs before after) {pending : Direct.Pending}
    {node : Fin size} {index : Fin next} (state : pending.Matches before node)
    (kept : step.keep node = some index) : pending.Matches after index := by
  obtain ⟨operator, saved, wire, literal⟩ := state
  refine ⟨(step.unchanged kept).trans operator, ?_⟩
  rcases step.keep_or_removed saved with ⟨other, retained⟩ | neg | pos | extra
  · exact ⟨other, (step.wiring (step.aux_image kept .first) _).mpr
      ⟨_, .wire wire, step.main_image retained⟩, (step.unchanged retained).trans literal⟩
  · have sign := step.active.1
    rw [← neg, literal] at sign
    cases sign
  · rw [pos] at wire
    cases (before.reciprocal wire).symm.trans (before.reciprocal step.active.2)
  · have link := (step.extra_operand extra).2.1
    have same := (before.reciprocal wire).symm.trans (before.reciprocal link)
    have gone := (step.removed step.cut.neg).mpr (.inl rfl)
    have equal : node = step.cut.neg := congrArg Port.node (Option.some.inj same)
    rw [equal, gone] at kept
    contradiction

theorem Reduces.pending (pending : Direct.Pending) {src : Port size} {target : Port next}
    (steps : Reduces defs before src after target)
    (state : ∃ node, src = .main node ∧ pending.Matches before node) :
    ∃ index, target = .main index ∧ pending.Matches after index := by
  induction steps with
  | refl => exact state
  | tail _ step mapped ih =>
    obtain ⟨node, rfl, current⟩ := ih state
    change (step.keep node).map Port.main = _ at mapped
    obtain ⟨index, kept, rfl⟩ := Option.map_eq_some_iff.mp mapped
    exact ⟨index, rfl, step.pending_kept current kept⟩

theorem Step.direct_resume (step : Step defs before after) {pending : Direct.Pending}
    (state : pending.Matches before step.cut.neg)
    (arrived : before.agent step.cut.pos = .num second)
    (rhs : Represents expose right (.num second)) :
    ∃ word result, pending.resume expose right = some word ∧
      step.image (.aux step.cut.neg .second) = some (.main result) ∧ after.agent result = .num word := by
  obtain ⟨operator, _, wire, saved⟩ := state
  obtain ⟨result, socket, output⟩ := step.rule.eval_result operator arrived wire saved
  refine ⟨_, result, ?_, by simp [image, Cut.image, socket], output⟩
  cases rhs with
  | num read => cases flag : pending.flipped <;> simp [Direct.Pending.resume, read, flag, Op.apply]

theorem Step.direct_delayed {middle : Nat} {waitingNet : Net middle}
    (step : Step defs before waitingNet) (finish : Step defs after finalNet)
    (operator : before.agent step.cut.neg = .opr op flipped)
    (literal : before.agent step.cut.pos = .num first)
    (waiting : ∀ node word, before.peer (.aux step.cut.neg .first) = some (.main node) →
      before.agent node ≠ .num word)
    {request : Port middle} (mapped : step.image (.aux step.cut.neg .first) = some request)
    (delay : Reduces defs waitingNet request after (.main finish.cut.neg))
    (arrived : after.agent finish.cut.pos = .num second)
    (lhs : Represents expose left (.num first)) (rhs : Represents expose right (.num second)) :
    ∃ word result, Direct.eval expose op flipped left right = some word ∧
      finish.image (.aux finish.cut.neg .second) = some (.main result) ∧
      finalNet.agent result = .num word := by
  obtain ⟨pending, node, started, input, _, state⟩ := step.direct_flip operator literal waiting lhs
  obtain ⟨index, same, retained⟩ := delay.pending pending
    ⟨node, Option.some.inj (mapped.symm.trans input), state⟩
  cases same
  obtain ⟨word, result, resumed, socket, output⟩ := finish.direct_resume retained arrived rhs
  exact ⟨word, result, by simp [Direct.eval, started, resumed], socket, output⟩

variable {net : Net size} {label : Nat} {value : Value}

theorem Step.copy_residual (step : Step defs net after)
    (agent : net.agent step.cut.neg = .dup label)
    (input : Receives net (.main step.cut.neg) value) (side : Side) :
    ∃ node, step.image (.aux step.cut.neg side) = some (.main node) := by
  obtain ⟨_, wire, proof⟩ := input
  rw [step.active.2] at wire
  cases wire
  cases proof with
  | num literal =>
    obtain ⟨copy, socket, _⟩ := step.rule.number agent literal side
    exact ⟨copy, by simp [Step.image, Cut.image, socket]⟩
  | pair data =>
    obtain ⟨grid⟩ := step.rule.pair agent data
    exact ⟨grid.col side, by simp [Step.image, Cut.image, grid.left]⟩

def Direct.dup (root : Site) (_side : Side) : Site := root

theorem Step.direct_dup (step : Step defs net after) {root : Site}
    (agent : net.agent step.cut.neg = .dup label)
    (input : Receives net (.main step.cut.neg) value) (repr : Represents expose root value)
    (side : Side) :
    ∃ node, step.image (.aux step.cut.neg side) = some (.main node) ∧
      Offers after (.main node) value ∧ Represents expose (Direct.dup root side) value ∧
      ∀ {count : Nat} {later : Net count} {target : Port count},
        Reduces defs after (.main node) later target → ∃ bound, ∀ fuel ≥ bound, ∀ query : Query,
          query.run later.expose (target, fuel) = query.run expose (Direct.dup root side) := by
  obtain ⟨node, mapped⟩ := step.copy_residual agent input side
  obtain ⟨_, wire, proof⟩ := input
  have physical := step.offers mapped (.dup side agent wire proof)
  exact ⟨node, mapped, physical, repr, fun steps => steps.observe physical repr⟩

end Pine
