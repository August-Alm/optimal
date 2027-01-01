import Pine.Operator
import Pine.Case

namespace Pine.Labels

variable {size next : Nat} {defs : Definitions} {net : Net size} {after : Net next}
  {label : Nat} {Result : Type}

theorem switch_square {cut : Cut size next} {extra fresh}
    (rule : Local defs net after cut extra fresh)
    (switch : net.agent cut.neg = .swi) (sup : net.agent cut.pos = .sup label) :
    Nonempty (Square after cut (operatorColumns label) (fun _ => .swi)) := by
  cases rule with
  | splice split => rw [Cut.split, switch, sup] at split; cases split
  | commute commute grid =>
    rw [switch, sup] at commute
    cases commute
    exact ⟨grid⟩
  | copy _ action | dispatch _ action | discard _ _ action | eval _ action | flip _ _ action =>
    rw [switch] at action; contradiction
  | unfold _ _ ref => rw [sup] at ref; contradiction

def arm (test : Word) : Side := if test = 0 then .first else .second

abbrev Arms (size : Nat) (Result : Type) := Port size → Choices → Side → Option Result

def observeSwitch (net : Net size) (test : Reader size) (arms : Arms size Result)
    (src : Port size) (choices : Choices) (resultHops testHops pairHops : Nat) : Option Result := do
  let some (.aux node .second, state) := walk net resultHops src choices | none
  let .swi := net.agent node | none
  let (primary, testState) ← walk net testHops (.main node) state
  let word ← test primary testState
  let (pair, pairState) ← walk net pairHops (.aux node .first) state
  arms pair pairState (arm word)

theorem switch_observation (step : Step defs net after)
    (switch : net.agent step.cut.neg = .swi) (sup : net.agent step.cut.pos = .sup label)
    {src : Port size} {here : Port next}
    (start : step.image src = some here) (input : net.peer src = some (.aux step.cut.neg .second))
    (choices : Choices) (test : Reader size) (test' : Reader next)
    (arms : Arms size Result) (arms' : Arms next Result)
    (agree : ∀ side rest, select choices label = some (side, rest) →
      ∃ dst target, net.peer (.aux step.cut.pos side) = some dst ∧ step.image dst = some target ∧
        test' target rest = test dst rest ∧
        ∀ word, test dst rest = some word →
          ∃ pair mapped, net.peer (.aux step.cut.neg .first) = some pair ∧
            step.image pair = some mapped ∧
            arms' mapped choices (arm word) = arms pair choices (arm word)) :
    observeSwitch after test' arms' here choices 1 0 1 =
      observeSwitch net test arms src choices 0 1 0 := by
  obtain ⟨rows, agents, result, mapped, operand⟩ :=
    square_routes step (switch_square step.rule switch sup) start input
  have initial : walk net 0 src choices = some (.aux step.cut.neg .second, choices) := by
    simp [walk, input]
  cases choice : select choices label with
  | none =>
    have missing : walk net 1 (.main step.cut.neg) choices = none := by
      simp [walk, step.active.2, sup, choice]
    simp [observeSwitch, initial, result, choice, switch, missing]
  | some selected =>
    obtain ⟨side, rest⟩ := selected
    obtain ⟨dst, target, edge, finish, read, needed⟩ := agree side rest choice
    have enter := (step.wiring (mapped side) _).mpr ⟨_, .wire edge, finish⟩
    have oldTest : walk net 1 (.main step.cut.neg) choices = some (dst, rest) := by
      simp [walk, step.active.2, sup, choice, edge]
    have newTest : walk after 0 (.main (rows side)) rest = some (target, rest) := by
      simp [walk, enter]
    cases value : test dst rest with
    | none => simp [observeSwitch, initial, result, choice, agents, switch, oldTest, newTest, read, value]
    | some word =>
      obtain ⟨pair, peer, wire, image, selectedArm⟩ := needed word value
      have oldPair : walk net 0 (.aux step.cut.neg .first) choices = some (pair, choices) := by
        simp [walk, wire]
      have newPair := operand choices side rest choice pair peer wire image
      simp [observeSwitch, initial, result, choice, agents, switch, oldTest, newTest, read, value,
        oldPair, newPair, selectedArm]

theorem delayed_arm (step : Step defs net after) (word : Word)
    (selector : net.agent step.cut.neg = .select) (pair : net.agent step.cut.pos = .pair 0)
    {src dst : Port size} {here there : Port next}
    (output : net.peer (.aux step.cut.neg (arm word)) = some src)
    (field : net.peer (.aux step.cut.pos (arm word)) = some dst)
    (start : step.image src = some here) (finish : step.image dst = some there) :
    after.peer here = some there := by
  have split : step.cut.split net := by
    rw [Cut.split, selector, pair]
    exact .fields
  exact step.splice_wire split (arm word) output field start finish

def directArms (net : Net size) (read : Port size → Choices → Option Result) : Arms size Result :=
  fun port choices side => do
    let .main node := port | none
    let .pair 0 := net.agent node | none
    let field ← net.peer (.aux node side)
    read field choices

theorem direct_delayed (step : Step defs net after) (word : Word) (choices : Choices)
    (selector : net.agent step.cut.neg = .select) (pair : net.agent step.cut.pos = .pair 0)
    {src dst : Port size} {here there : Port next}
    (output : net.peer (.aux step.cut.neg (arm word)) = some src)
    (field : net.peer (.aux step.cut.pos (arm word)) = some dst)
    (start : step.image src = some here) (finish : step.image dst = some there)
    (read : Port size → Choices → Option Result) (read' : Port next → Choices → Option Result)
    (agree : read' there choices = read dst choices) :
    (after.peer here).bind (fun target => read' target choices) =
      directArms net read (.main step.cut.pos) choices (arm word) := by
  simp [directArms, pair, field, delayed_arm step word selector pair output field start finish, agree]

theorem unused_arm {node sup : Fin size} {src dst pair : Port size}
    (switch : net.agent node = .swi) (superposition : net.agent sup = .sup label)
    (input : net.peer src = some (.aux node .second))
    (principal : net.peer (.main node) = some (.main sup))
    (side : Side) (rest : Choices) (selected : net.peer (.aux sup side) = some dst)
    (operand : net.peer (.aux node .first) = some pair)
    (test : Reader size) (word : Word) (value : test dst rest = some word)
    (read : Port size → Choices → Option Result) (answer : Result)
    (chosen : read pair (push rest label side) = some answer) :
    observeSwitch net test (fun port choices field =>
      if field = arm word then read port choices else none) src (push rest label side) 0 1 0 =
      some answer := by
  simp [observeSwitch, walk, input, switch, principal, superposition, cancel, selected,
    value, operand, chosen]

end Pine.Labels
