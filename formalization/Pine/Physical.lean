import Pine.Advance
import Pine.Chase
import Pine.Case

namespace Pine.Advance

def fields : List Hop → List Side
  | [] => []
  | .field _ side :: rest => side :: fields rest
  | .fan .. :: rest => fields rest

def choices : List Hop → List (Nat × Side)
  | [] => []
  | .field .. :: rest => choices rest
  | .fan label side :: rest => (label, side) :: choices rest

def inversions : List Hop → Nat
  | [] => 0
  | .field .. :: rest => inversions rest
  | .fan .. :: rest => (fields rest).length + inversions rest

inductive Swap : List Hop → List Hop → Prop where
  | here {label side tag field rest} : Swap (.fan label side :: .field tag field :: rest)
      (.field tag field :: .fan label side :: rest)
  | under {before after} (hop : Hop) : Swap before after → Swap (hop :: before) (hop :: after)

theorem Swap.decreases {before after : List Hop} (swap : Swap before after) :
    fields after = fields before ∧ choices after = choices before ∧
    inversions after + 1 = inversions before := by
  induction swap with
  | here => simp [fields, choices, inversions]; omega
  | under hop _ ih =>
    cases hop <;> simp [fields, choices, inversions, ih.1, ih.2.1, ih.2.2, Nat.add_assoc]

variable {size next : Nat} {defs : Definitions} {net : Net size} {after : Net next}

inductive Crossing (step : Step defs net after) (dst : Port size) : Port size → List Hop → Prop where
  | atCut {src label side tag field rest} : net.peer src = some (.aux step.cut.neg side) →
      net.agent step.cut.neg = .dup label → net.agent step.cut.pos = .pair tag →
      Path net (.aux step.cut.pos field) rest dst → Retains step (.aux step.cut.pos field) rest →
      Crossing step dst src (.fan label side :: .field tag field :: rest)
  | field {src node tag side rest kept} : net.peer src = some (.main node) →
      net.agent node = .pair tag → step.keep node = some kept →
      Crossing step dst (.aux node side) rest → Crossing step dst src (.field tag side :: rest)
  | fan {src node label side rest kept} : net.peer src = some (.aux node side) →
      net.agent node = .dup label → step.keep node = some kept →
      Crossing step dst (.main node) rest → Crossing step dst src (.fan label side :: rest)

theorem Crossing.residual {step : Step defs net after} {src dst : Port size} {route : List Hop}
    {here there : Port next} (cut : Crossing step dst src route)
    (start : step.image src = some here) (finish : step.image dst = some there) :
    Path net src route dst ∧ ∃ moved, Swap route moved ∧ Path after here moved there := by
  induction cut generalizing here with
  | @atCut src label side tag field rest edge fan pair tail live =>
    obtain ⟨row, mapped, copy, path⟩ := cross step fan pair side field start edge
    refine ⟨.fan edge fan (.field step.active.2 pair tail), _, .here, ?_⟩
    cases path with
    | field input agent last =>
      cases last with
      | stop wire => exact .field input agent (.fan wire copy (tail.transport step live mapped finish))
  | @field src node tag side rest kept edge agent survives _ ih =>
    obtain ⟨before, moved, swap, path⟩ := ih (step.aux_image survives side)
    exact ⟨.field edge agent before, _, .under (.field tag side) swap,
      .field ((step.wiring start _).mpr ⟨_, .wire edge, step.main_image survives⟩)
        ((step.unchanged survives).trans agent) path⟩
  | @fan src node label side rest kept edge agent survives _ ih =>
    obtain ⟨before, moved, swap, path⟩ := ih (step.main_image survives)
    exact ⟨.fan edge agent before, _, .under (.fan label side) swap,
      .fan ((step.wiring start _).mpr ⟨_, .wire edge, step.aux_image survives side⟩)
        ((step.unchanged survives).trans agent) path⟩

variable {Site : Type} {cache : Schedule.Cache Site} {root key : Site} {query : Query}

inductive Aligned (cache : Schedule.Cache Site) : Site → List Hop → Site → Prop where
  | stop {site} : Aligned cache site [] site
  | field {site tag left right side rest target} : cache site = some (.pair tag left right) →
      Aligned cache (if side = .first then left else right) rest target →
      Aligned cache site (.field tag side :: rest) target
  | fan {site label side rest target} : Aligned cache site rest target →
      Aligned cache site (.fan label side :: rest) target

theorem Aligned.swap {before after : List Hop} (aligned : Aligned cache root before key)
    (move : Swap before after) : Aligned cache root after key := by
  induction move generalizing root with
  | here =>
    cases aligned with
    | fan tail => cases tail with
      | field hit more => exact .field hit (.fan more)
  | under hop _ ih =>
    cases aligned with
    | fan tail => exact .fan (ih tail)
    | field hit tail => exact .field hit (ih tail)

theorem Aligned.request {route : List Hop} (aligned : Aligned cache root route key)
    (needed : query.requiresPath (fields route)) : Schedule.Request cache query root key := by
  apply Schedule.Request.path needed
  clear needed
  induction aligned with
  | stop => rfl
  | fan _ ih => exact ih
  | field hit _ ih => simpa only [fields, endpoint, hit] using ih

def Arithmetic (code : Schedule.Code Site) (op : Op) (flip : Bool) (lhs rhs : Site) : Prop :=
  ∃ resume : Layer Site → Layer Site → Schedule.Code Site,
    code = .ask lhs (fun first => .ask rhs (resume first)) ∧
    ∀ first second, resume (.num first) (.num second) = .done (.num (op.apply flip first second))

theorem publish [DecidableEq Site] (step : Step defs net after) {src : Port size} {route : List Hop}
    {here : Port next} {op : Op} {flip : Bool} {first second : Word} {operand : Fin size}
    {program : Schedule.Program Site} {lhs rhs : Site}
    (path : Path net src route (.aux step.cut.neg .second)) (start : step.image src = some here)
    (operator : net.agent step.cut.neg = .opr op flip) (literal : net.agent step.cut.pos = .num first)
    (wire : net.peer (.aux step.cut.neg .first) = some (.main operand)) (other : net.agent operand = .num second)
    (aligned : Aligned cache root route key) (needed : query.requiresPath (fields route))
    (pending : query.run cache root = none) (missing : cache key = none)
    (code : Arithmetic (program key) op flip lhs rhs)
    (left : cache lhs = some (.num first)) (right : cache rhs = some (.num second)) :
    ∃ result word, Path after here route (.main result) ∧ after.agent result = .num word ∧
      Schedule.Step program query root cache (Schedule.save cache key (.num word)) := by
  obtain ⟨result, delivered, value⟩ := path.numeric step start operator literal wire other
  obtain ⟨resume, reads, compute⟩ := code
  exact ⟨result, _, delivered, value, .publish pending (aligned.request needed)
    (.finish missing (by simp [reads, Schedule.Code.run, left, right, compute]))⟩

theorem pending_case (step : Step defs net after) {consumer : Fin size}
    {argument caller : Port size} {payload result : Port next}
    (call : net.agent step.cut.neg = .app) (handler : net.agent step.cut.pos = .lam)
    (test : net.agent consumer = .case2)
    (arg : net.peer (.aux step.cut.neg .first) = some argument)
    (bind : net.peer (.aux step.cut.pos .first) = some (.main consumer))
    (returnTo : net.peer (.aux step.cut.neg .second) = some caller)
    (body : net.peer (.aux step.cut.pos .second) = some (.aux consumer .second))
    (argMap : step.image argument = some payload) (callerMap : step.image caller = some result) :
    ∃ kept, step.keep consumer = some kept ∧ after.agent kept = .case2 ∧
      after.peer (.main kept) = some payload ∧ Path after result [] (.aux kept .second) := by
  have live : step.keep consumer ≠ none := by
    intro removed
    rcases (step.removed consumer).mp removed with eq | eq | extra
    · rw [eq, call] at test; contradiction
    · rw [eq, handler] at test; contradiction
    · obtain ⟨word, numeric⟩ := (step.extra_operand extra).1
      rw [test] at numeric; contradiction
  obtain ⟨kept, same⟩ := Option.ne_none_iff_exists'.mp live
  obtain ⟨input, output⟩ := step.beta_delivery call handler arg bind returnTo body argMap
    (step.main_image same) callerMap (step.aux_image same .second)
  exact ⟨kept, same, (step.unchanged same).trans test, input, .stop output⟩

structure Focus where
  size : Nat
  net : Net size
  src : Port size
  route : List Hop
  operator : Fin size

structure Ready (current : Focus) (op : Op) (flip : Bool) (first second : Word) : Prop where
  path : Path current.net current.src current.route (.aux current.operator .second)
  action : current.net.agent current.operator = .opr op flip
  primary : ∃ node, current.net.peer (.main current.operator) = some (.main node) ∧
    current.net.agent node = .num first
  other : ∃ node, current.net.peer (.aux current.operator .first) = some (.main node) ∧
    current.net.agent node = .num second

variable {current later : Focus} {op : Op} {flip : Bool} {first second : Word}

theorem Crossing.agents {step : Step defs net after} {src dst : Port size} {route : List Hop}
    (cut : Crossing step dst src route) :
    (∃ label, net.agent step.cut.neg = .dup label) ∧ (∃ tag, net.agent step.cut.pos = .pair tag) := by
  induction cut with
  | atCut _ fan pair => exact ⟨⟨_, fan⟩, ⟨_, pair⟩⟩
  | field _ _ _ _ ih | fan _ _ _ _ ih => exact ih

private theorem no_extra {cut : Cut size next} {extra fresh label}
    (rule : Local defs net after cut extra fresh) (fan : net.agent cut.neg = .dup label) :
    extra = none := by
  cases rule <;> first | rfl | simp_all

structure Shift (defs : Definitions) (current later : Focus) where
  step : Step defs current.net later.net
  cut : Crossing step (.aux current.operator .second) current.src current.route
  start : step.image current.src = some later.src
  operator : step.keep current.operator = some later.operator
  order : Swap current.route later.route
  path : Path later.net later.src later.route (.aux later.operator .second)

theorem Shift.preserves (move : Shift defs current later) (ready : Ready current op flip first second) :
    Ready later op flip first second := by
  obtain ⟨⟨label, fan⟩, ⟨tag, pair⟩⟩ := move.cut.agents
  have retain : ∀ node word, current.net.agent node = .num word →
      ∃ target, move.step.keep node = some target := by
    intro node word number
    apply Option.ne_none_iff_exists'.mp
    intro gone
    rcases (move.step.removed node).mp gone with eq | eq | extra
    · rw [eq, fan] at number; contradiction
    · rw [eq, pair] at number; contradiction
    · rw [no_extra move.step.rule fan] at extra; contradiction
  obtain ⟨left, input, literal⟩ := ready.primary
  obtain ⟨right, wire, other⟩ := ready.other
  obtain ⟨left', keptLeft⟩ := retain left first literal
  obtain ⟨right', keptRight⟩ := retain right second other
  exact ⟨move.path, (move.step.unchanged move.operator).trans ready.action,
    ⟨left', (move.step.wiring (move.step.main_image move.operator) _).mpr
      ⟨_, .wire input, move.step.main_image keptLeft⟩, (move.step.unchanged keptLeft).trans literal⟩,
    ⟨right', (move.step.wiring (move.step.aux_image move.operator .first) _).mpr
      ⟨_, .wire wire, move.step.main_image keptRight⟩, (move.step.unchanged keptRight).trans other⟩⟩

theorem Ready.shift (ready : Ready current op flip first second)
    (step : Step defs current.net after) {here : Port next}
    (cut : Crossing step (.aux current.operator .second) current.src current.route)
    (start : step.image current.src = some here) :
    ∃ (route : List Hop) (operator : Fin next),
      Nonempty (Shift defs current ⟨next, after, here, route, operator⟩) := by
  obtain ⟨⟨label, fan⟩, ⟨tag, pair⟩⟩ := cut.agents
  have keep : step.keep current.operator ≠ none := by
    intro gone
    have action := ready.action
    rcases (step.removed current.operator).mp gone with eq | eq | extra
    · rw [eq, fan] at action; contradiction
    · rw [eq, pair] at action; contradiction
    · rw [no_extra step.rule fan] at extra; contradiction
  obtain ⟨operator, kept⟩ := Option.ne_none_iff_exists'.mp keep
  obtain ⟨_, route, order, path⟩ := cut.residual start (step.aux_image kept .second)
  exact ⟨route, operator, ⟨⟨step, cut, start, kept, order, path⟩⟩⟩

end Pine.Advance
