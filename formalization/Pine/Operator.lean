import Pine.Labels

namespace Pine.Labels

variable {size next : Nat} {defs : Definitions} {net : Net size} {after : Net next}
  {op : Op} {flipped : Bool} {label : Nat}

def operatorColumns (label : Nat) : Side → Agent
  | .first => .dup label
  | .second => .sup label

theorem operator_square {cut : Cut size next} {extra fresh}
    (rule : Local defs net after cut extra fresh)
    (operator : net.agent cut.neg = .opr op flipped) (sup : net.agent cut.pos = .sup label) :
    Nonempty (Square after cut (operatorColumns label) (fun _ => .opr op flipped)) := by
  cases rule with
  | splice split => rw [Cut.split, operator, sup] at split; cases split
  | commute commute grid =>
    rw [operator, sup] at commute
    cases commute
    exact ⟨grid⟩
  | copy _ fan | dispatch _ fan | discard _ _ fan => rw [operator] at fan; contradiction
  | eval _ _ literal | flip _ _ _ literal | unfold _ _ literal => rw [sup] at literal; contradiction

theorem restore {choices rest : Choices} {side : Side}
    (selected : select choices label = some (side, rest)) : push rest label side = choices := by
  unfold select at selected
  cases stack : choices label with
  | nil => simp [stack] at selected
  | cons head tail =>
    rw [stack] at selected
    cases selected
    funext key
    by_cases hit : key = label
    · subst key; simp [push, write, stack]
    · simp [push, write, hit]

theorem square_routes (step : Step defs net after) {action : Agent}
  (square : Nonempty (Square after step.cut (operatorColumns label) (fun _ => action)))
    {src : Port size} {here : Port next}
    (start : step.image src = some here) (input : net.peer src = some (.aux step.cut.neg .second)) :
    ∃ rows : Side → Fin next,
      (∀ side, after.agent (rows side) = action) ∧
      (∀ choices, walk after 1 here choices = (select choices label).map
        (fun (side, rest) => (.aux (rows side) .second, rest))) ∧
      (∀ side, step.image (.aux step.cut.pos side) = some (.main (rows side))) ∧
      (∀ choices side rest, select choices label = some (side, rest) →
        ∀ operand target, net.peer (.aux step.cut.neg .first) = some operand →
        step.image operand = some target →
        walk after 1 (.aux (rows side) .first) rest = some (target, choices)) := by
  obtain ⟨grid⟩ := square
  have distinct := Ne.symm step.active_distinct
  have mapped (side : Side) : step.image (.aux step.cut.neg side) = some (.main (grid.col side)) := by
    simp [Step.image, Cut.image, grid.left]
  have enter := (step.wiring start _).mpr ⟨_, .wire input, mapped .second⟩
  refine ⟨grid.row, grid.rowAgent, ?_, ?_, ?_⟩
  · intro choices
    cases choice : select choices label with
    | none => simp [walk, enter, grid.colAgent, operatorColumns, choice]
    | some selected =>
      obtain ⟨side, rest⟩ := selected
      simp [walk, enter, grid.colAgent, operatorColumns, choice, grid.cross]
  · intro side
    simp [Step.image, Cut.image, distinct, grid.right]
  · intro choices side rest choice operand target edge finish
    have leave := (step.wiring (mapped .first) _).mpr ⟨_, .wire edge, finish⟩
    simp [walk, after.reciprocal (grid.cross .first side), grid.colAgent, operatorColumns,
      leave, restore choice]

abbrev operator_routes (step : Step defs net after)
    (operator : net.agent step.cut.neg = .opr op flipped)
    (sup : net.agent step.cut.pos = .sup label)
    {src : Port size} {here : Port next}
    (start : step.image src = some here) (input : net.peer src = some (.aux step.cut.neg .second)) :=
  square_routes step (operator_square step.rule operator sup) start input

abbrev Reader (size : Nat) := Port size → Choices → Option Word

def observeOperator (net : Net size) (read : Reader size) (src : Port size) (choices : Choices)
    (resultHops primaryHops operandHops : Nat) : Option Word := do
  let some (.aux node .second, state) := walk net resultHops src choices | none
  let .opr action flip := net.agent node | none
  let (primary, primaryState) ← walk net primaryHops (.main node) state
  let first ← read primary primaryState
  let (operand, operandState) ← walk net operandHops (.aux node .first) state
  let second ← read operand operandState
  return action.apply flip first second

theorem operator_observation (step : Step defs net after)
    (operator : net.agent step.cut.neg = .opr op flipped)
    (sup : net.agent step.cut.pos = .sup label)
    {src : Port size} {here : Port next}
    (start : step.image src = some here) (input : net.peer src = some (.aux step.cut.neg .second))
    (choices : Choices) (beforeRead : Reader size) (afterRead : Reader next)
    (agree : ∀ side rest, select choices label = some (side, rest) →
      ∀ socket state, (socket = .aux step.cut.pos side ∧ state = rest) ∨
        (socket = .aux step.cut.neg .first ∧ state = choices) →
      ∃ dst target, net.peer socket = some dst ∧ step.image dst = some target ∧
        afterRead target state = beforeRead dst state) :
    observeOperator after afterRead here choices 1 0 1 =
      observeOperator net beforeRead src choices 0 1 0 := by
  obtain ⟨rows, agents, result, mapped, operand⟩ := operator_routes step operator sup start input
  have initial : walk net 0 src choices = some (.aux step.cut.neg .second, choices) := by
    simp [walk, input]
  cases choice : select choices label with
  | none =>
    have missing : walk net 1 (.main step.cut.neg) choices = none := by
      simp [walk, step.active.2, sup, choice]
    simp [observeOperator, initial, result, choice, operator, missing]
  | some selected =>
    obtain ⟨side, rest⟩ := selected
    obtain ⟨first, primary, left, leftMap, leftRead⟩ :=
      agree side rest choice _ _ (.inl ⟨rfl, rfl⟩)
    obtain ⟨second, shared, right, rightMap, rightRead⟩ :=
      agree side rest choice _ _ (.inr ⟨rfl, rfl⟩)
    have primaryEdge := (step.wiring (mapped side) _).mpr ⟨_, .wire left, leftMap⟩
    have primaryBefore : walk net 1 (.main step.cut.neg) choices = some (first, rest) := by
      simp [walk, step.active.2, sup, choice, left]
    have primaryAfter : walk after 0 (.main (rows side)) rest = some (primary, rest) := by
      simp [walk, primaryEdge]
    have operandBefore : walk net 0 (.aux step.cut.neg .first) choices = some (second, choices) := by
      simp [walk, right]
    have operandAfter := operand choices side rest choice second shared right rightMap
    simp [observeOperator, initial, result, choice, agents, operator, primaryBefore, primaryAfter,
      operandBefore, operandAfter, leftRead, rightRead]

example : Op.lt.apply false (-1) 0 = 1 := by decide
example : Op.lt.apply true (-1) 0 = 0 := by decide
example : Op.eq.apply false (-1) (-1) = 1 := by decide
example : Op.eq.apply true (-1) 0 = 0 := by decide

end Pine.Labels
