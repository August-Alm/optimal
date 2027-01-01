import Pine.Labels
import Pine.Case
import Pine.Hybrid

namespace Pine.Labels

variable {size mid next : Nat} {defs : Definitions} {net : Net size} {middle : Net mid}
  {after : Net next} {label : Nat}

def closureRows (label : Nat) : Side → Agent
  | .first => .sup label
  | .second => .dup label

theorem closure_square {cut : Cut size next} {extra fresh}
    (rule : Local defs net after cut extra fresh)
    (fan : net.agent cut.neg = .dup label) (closure : net.agent cut.pos = .lam) :
    Nonempty (Square after cut (fun _ => .lam) (closureRows label)) := by
  cases rule with
  | splice split => rw [Cut.split, fan, closure] at split; cases split
  | commute commute grid =>
    rw [fan, closure] at commute
    cases commute
    exact ⟨grid⟩
  | copy _ _ literal | eval _ _ literal | flip _ _ _ literal | unfold _ _ literal =>
    rw [closure] at literal; contradiction
  | dispatch _ test | discard _ _ test => rw [fan] at test; contradiction

private theorem kept {node : Fin size} (step : Step defs net after)
    (neg : net.agent node ≠ net.agent step.cut.neg) (pos : net.agent node ≠ net.agent step.cut.pos)
    (notNum : ∀ word, net.agent node ≠ .num word) : ∃ copy, step.keep node = some copy := by
  rcases step.keep_or_removed node with live | left | right | extra
  · exact live
  · exact False.elim (neg (congrArg net.agent left))
  · exact False.elim (pos (congrArg net.agent right))
  · obtain ⟨word, eq⟩ := (step.extra_operand extra).1
    exact False.elim (notNum word eq)

theorem copied_case (copy : Step defs net middle) (apply : Step defs middle after)
    {call test : Fin size} {side : Side} {argument caller : Port size}
    {input output : Port mid} {payload result : Port next}
    (fan : net.agent copy.cut.neg = .dup label) (closure : net.agent copy.cut.pos = .lam)
    (app : net.agent call = .app) (caseAgent : net.agent test = .case2)
    (selectCopy : net.peer (.main call) = some (.aux copy.cut.neg side))
    (binder : net.peer (.aux copy.cut.pos .first) = some (.main test))
    (body : net.peer (.aux copy.cut.pos .second) = some (.aux test .second))
    (arg : net.peer (.aux call .first) = some argument)
    (out : net.peer (.aux call .second) = some caller)
    (same : copy.keep call = some apply.cut.neg)
    (argMap : copy.image argument = some input) (outMap : copy.image caller = some output)
    (argFinal : apply.image input = some payload) (outFinal : apply.image output = some result) :
    ∃ current final, copy.keep test = some current ∧ apply.keep current = some final ∧
      after.agent final = .case2 ∧ ∀ choices,
        walk after 1 result choices = some (.aux final .second, push choices label side) ∧
        walk after 1 (.main final) (push choices label side) = some (payload, choices) := by
  obtain ⟨grid⟩ := closure_square copy.rule fan closure
  have left : copy.image (.aux copy.cut.neg side) = some (.main (grid.col side)) := by
    simp [Step.image, Cut.image, grid.left]
  have right : ∀ field, copy.image (.aux copy.cut.pos field) = some (.main (grid.row field)) := by
    intro field; simp [Step.image, Cut.image, Ne.symm copy.active_distinct, grid.right]
  have selected := (copy.wiring (copy.main_image same) _).mpr ⟨_, .wire selectCopy, left⟩
  have aligned : apply.cut.pos = grid.col side := by simpa using apply.active.2.symm.trans selected
  have callAgent := (copy.unchanged same).trans app
  have lam : middle.agent apply.cut.pos = .lam := by rw [aligned, grid.colAgent]
  have sup : middle.agent (grid.row .first) = .sup label := grid.rowAgent .first
  have dup : middle.agent (grid.row .second) = .dup label := grid.rowAgent .second
  obtain ⟨current, first⟩ := kept (node := test) copy (by simp [caseAgent, fan])
    (by simp [caseAgent, closure]) (by simp [caseAgent])
  have pending := (copy.unchanged first).trans caseAgent
  obtain ⟨final, second⟩ := kept (node := current) apply (by simp [pending, callAgent])
    (by simp [pending, lam]) (by simp [pending])
  obtain ⟨join, joinMap⟩ := kept (node := grid.row .first) apply (by simp [sup, callAgent])
    (by simp [sup, lam]) (by simp [sup])
  obtain ⟨split, splitMap⟩ := kept (node := grid.row .second) apply (by simp [dup, callAgent])
    (by simp [dup, lam]) (by simp [dup])
  have incoming := (copy.wiring (copy.aux_image same .first) _).mpr ⟨_, .wire arg, argMap⟩
  have outgoing := (copy.wiring (copy.aux_image same .second) _).mpr ⟨_, .wire out, outMap⟩
  have crossed : ∀ field, middle.peer (.aux apply.cut.pos field) = some (.aux (grid.row field) side) := by
    intro field; rw [aligned, grid.cross]
  obtain ⟨delivered, returned⟩ := apply.beta_delivery callAgent lam incoming (crossed .first)
    outgoing (crossed .second) argFinal (apply.aux_image joinMap side) outFinal (apply.aux_image splitMap side)
  have bind := (copy.wiring (right .first) _).mpr ⟨_, .wire binder, copy.main_image first⟩
  have produce := (copy.wiring (right .second) _).mpr ⟨_, .wire body, copy.aux_image first .second⟩
  have testEdge := after.reciprocal ((apply.wiring (apply.main_image joinMap) _).mpr
    ⟨_, .wire bind, apply.main_image second⟩)
  have bodyEdge := (apply.wiring (apply.main_image splitMap) _).mpr
    ⟨_, .wire produce, apply.aux_image second .second⟩
  refine ⟨current, final, first, second, (apply.unchanged second).trans pending, ?_⟩
  intro choices
  simp [walk, returned, (apply.unchanged splitMap).trans dup, bodyEdge, testEdge,
    (apply.unchanged joinMap).trans sup, cancel, delivered]

open Schedule

def caseInput {Site : Type} (net : Net next) (name : Port next → Choices → Site)
    (result : Port next) (choices : Choices) : Option Site := do
  let (.aux test .second, context) ← walk net 1 result choices | none
  match net.agent test with
  | .case2 =>
    let (input, rest) ← walk net 1 (.main test) context
    return name input rest
  | _ => none

theorem case_chase {Site : Type} [DecidableEq Site] {program : Program Site} {query : Query}
    {root key : Site} {cache full : Cache Site} {keys : List Site} {answer : Word}
    {test : Fin next} {result payload : Port next} {choices context : Choices}
    (name : Port next → Choices → Site) (bound : Nat) (definitions : Definitions)
    (pending : after.agent test = .case2)
    (body : walk after 1 result choices = some (.aux test .second, context))
    (argument : walk after 1 (.main test) context = some (payload, choices))
    (built : Built program full keys) (success : query.run full root = some answer)
    (live : Valid program query root full (cache, some key)) (blocked : query.run cache root = none)
    {resume : Layer Site → Schedule.Code Site} (code : program key = .ask (name payload choices) resume)
    (missing : cache (name payload choices) = none) :
    ∃ dep, caseInput after name result choices = some dep ∧
      Advance.Transition definitions program query root bound
        (.ordinary (cache, some key)) (.ordinary (cache, some dep)) ∧
      Valid program query root full (cache, some dep) ∧
      keys.length - keys.idxOf dep < keys.length - keys.idxOf key := by
  have move : Move program query root (cache, some key) (cache, some (name payload choices)) :=
    .chase (by simp [code, Schedule.Code.run, missing])
  refine ⟨name payload choices, by simp [caseInput, body, pending, argument], .ordinary move, ?_⟩
  obtain ⟨valid, publication | ⟨_, less⟩⟩ := (evaluator_refines built success).simulate
    (cache, some key) (cache, some (name payload choices)) live blocked move
  · have different : ∀ {read next : Cache Site}, Schedule.Step program query root read next → read ≠ next := by
      intro read next step
      cases step with
      | @publish _ dest layer _ request work =>
        clear request
        have absent : read dest = none := by
          induction work with
          | finish absent _ => exact absent
          | follow _ _ _ ih => exact ih
        intro equal
        have found := congrFun equal dest
        simp [absent, save] at found
    exact False.elim (different publication rfl)
  · exact ⟨valid, less⟩

end Pine.Labels
