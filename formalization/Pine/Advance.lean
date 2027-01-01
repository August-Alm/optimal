import Pine.Residual
import Pine.Operational

namespace Pine.Advance

inductive Hop where
  | field (tag : Nat) (side : Side)
  | fan (label : Nat) (side : Side)

variable {size next : Nat} {defs : Definitions} {net : Net size} {after : Net next}

inductive Path (net : Net size) : Port size → List Hop → Port size → Prop where
  | stop {src dst} : net.peer src = some dst → Path net src [] dst
  | field {src node tag side rest dst} : net.peer src = some (.main node) →
      net.agent node = .pair tag → Path net (.aux node side) rest dst →
      Path net src (.field tag side :: rest) dst
  | fan {src node label side rest dst} : net.peer src = some (.aux node side) →
      net.agent node = .dup label → Path net (.main node) rest dst →
      Path net src (.fan label side :: rest) dst

theorem Path.unique {src left right : Port size} {route : List Hop}
    (first : Path net src route left) (second : Path net src route right) : left = right := by
  induction first with
  | stop wire => cases second with | stop other => exact Option.some.inj (wire.symm.trans other)
  | field wire _ _ ih =>
    cases second with
    | field other _ tail => cases wire.symm.trans other; exact ih tail
  | fan wire _ _ ih =>
    cases second with
    | fan other _ tail => cases wire.symm.trans other; exact ih tail

def Retains (step : Step defs net after) (src : Port size) : List Hop → Prop
  | [] => True
  | hop :: rest => ∃ port, net.peer src = some port ∧ step.keep port.node ≠ none ∧
      Retains step (match hop with
        | .field _ side => .aux port.node side
        | .fan .. => .main port.node) rest

theorem Path.transport (step : Step defs net after) {src dst : Port size} {route : List Hop}
    {here there : Port next} (path : Path net src route dst) (live : Retains step src route)
    (start : step.image src = some here) (finish : step.image dst = some there) :
    Path after here route there := by
  induction path generalizing here with
  | stop wire => exact .stop ((step.wiring start _).mpr ⟨_, .wire wire, finish⟩)
  | field wire agent _ ih =>
    obtain ⟨port, edge, kept, more⟩ := live
    cases wire.symm.trans edge
    obtain ⟨target, eq⟩ := Option.ne_none_iff_exists'.mp kept
    exact .field ((step.wiring start _).mpr ⟨_, .wire wire, step.main_image eq⟩)
      ((step.unchanged eq).trans agent) (ih more (step.aux_image eq _) finish)
  | fan wire agent _ ih =>
    obtain ⟨port, edge, kept, more⟩ := live
    cases wire.symm.trans edge
    obtain ⟨target, eq⟩ := Option.ne_none_iff_exists'.mp kept
    exact .fan ((step.wiring start _).mpr ⟨_, .wire wire, step.aux_image eq _⟩)
      ((step.unchanged eq).trans agent) (ih more (step.main_image eq) finish)

theorem Path.numeric (step : Step defs net after) {src : Port size} {route : List Hop}
    {here : Port next} {op : Op} {flipped : Bool} {first second : Word} {operand : Fin size}
    (path : Path net src route (.aux step.cut.neg .second))
    (start : step.image src = some here)
    (operator : net.agent step.cut.neg = .opr op flipped)
    (literal : net.agent step.cut.pos = .num first)
    (wire : net.peer (.aux step.cut.neg .first) = some (.main operand))
    (other : net.agent operand = .num second) :
    ∃ result, Path after here route (.main result) ∧
      after.agent result = .num (op.apply flipped first second) := by
  obtain ⟨result, socket, output⟩ := step.rule.eval_result operator literal wire other
  have retained : ∀ node, net.agent node ≠ .opr op flipped → net.agent node ≠ .num first →
      net.agent node ≠ .num second → step.keep node ≠ none := by
    intro node notOp notFirst notSecond gone
    rcases (step.removed node).mp gone with rfl | rfl | extra
    · exact notOp operator
    · exact notFirst literal
    · have same := (step.extra_operand extra).2.1.symm.trans wire
      cases same
      exact notSecond other
  refine ⟨result, path.transport step ?_ start (by simp [Step.image, Cut.image, socket]), output⟩
  suffices all : ∀ {source hops target}, Path net source hops target → Retains step source hops from all path
  intro source hops target current
  induction current with
  | stop => exact True.intro
  | field edge agent _ ih =>
    exact ⟨_, edge, retained _ (by simp [Port.node, agent]) (by simp [Port.node, agent])
      (by simp [Port.node, agent]), ih⟩
  | fan edge agent _ ih =>
    exact ⟨_, edge, retained _ (by simp [Port.node, agent]) (by simp [Port.node, agent])
      (by simp [Port.node, agent]), ih⟩

theorem cross (step : Step defs net after) {src : Port size} {here : Port next}
    {label tag : Nat} (fan : net.agent step.cut.neg = .dup label)
    (pair : net.agent step.cut.pos = .pair tag) (side field : Side)
    (start : step.image src = some here)
    (wire : net.peer src = some (.aux step.cut.neg side)) :
    ∃ row, step.image (.aux step.cut.pos field) = some (.main row) ∧
      after.agent row = .dup label ∧
      Path after here [.field tag field] (.aux row side) := by
  obtain ⟨columns, rows, left, right, cols, fans, crossing, _⟩ := step.pair_routes fan pair
  have distinct : step.cut.pos ≠ step.cut.neg := by
    intro eq
    rw [eq, fan] at pair
    contradiction
  refine ⟨rows field, by simp [Step.image, Cut.image, distinct, right], fans field, ?_⟩
  have mapped : step.image (.aux step.cut.neg side) = some (.main (columns side)) := by
    simp [Step.image, Cut.image, left]
  exact .field ((step.wiring start _).mpr ⟨_, .wire wire, mapped⟩) (cols side)
    (.stop (crossing side field))

end Pine.Advance
