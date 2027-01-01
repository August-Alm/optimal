import Pine.Physical

namespace Pine.Advance

open Schedule

variable {Site : Type} {program : Program Site} {cache full : Cache Site} {query : Query}
  {root key : Site} {defs : Definitions} {current later : Focus} {word : Word}

inductive Eligible (program : Program Site) (query : Query) (root key : Site)
    (cache : Cache Site) (current : Focus) : Prop where
  | ready {op flip first second lhs rhs} : Ready current op flip first second →
      Aligned cache root current.route key → query.requiresPath (fields current.route) →
      cache key = none → Arithmetic (program key) op flip lhs rhs →
      cache lhs = some (.num first) → cache rhs = some (.num second) →
      Eligible program query root key cache current

theorem Eligible.shift (eligible : Eligible program query root key cache current)
    (move : Shift defs current later) : Eligible program query root key cache later := by
  cases eligible with
  | ready ready aligned needed missing code left right =>
    exact .ready (move.preserves ready) (aligned.swap move.order)
      (by rw [move.order.decreases.1]; exact needed) missing code left right

inductive Delivered (defs : Definitions) (current : Focus) (word : Word) : Prop where
  | eval {size} {after : Net size} {here result} (step : Pine.Step defs current.net after) :
      step.cut.neg = current.operator → step.image current.src = some here →
      Path after here current.route (.main result) → after.agent result = .num word →
      Delivered defs current word

variable [DecidableEq Site]

theorem Eligible.publish (eligible : Eligible program query root key cache current)
    (pending : query.run cache root = none) (delivery : Delivered defs current word) :
    Schedule.Step program query root cache (save cache key (.num word)) := by
  cases eligible with
  | ready ready aligned needed missing code left right =>
    cases delivery with
    | eval step same start path number =>
      obtain ⟨primary, wire, literal⟩ := ready.primary
      obtain ⟨operand, other, value⟩ := ready.other
      have active := step.active.2
      rw [same, wire] at active
      cases active
      obtain ⟨node, observed, actual, output, progress⟩ := Advance.publish step
        (by rw [same]; exact ready.path) start (by rw [same]; exact ready.action)
        literal (by rw [same]; exact other) value aligned needed pending missing code left right
      cases path.unique actual
      cases number.symm.trans output
      exact progress

inductive State (Site : Type) where
  | ordinary (cursor : Cursor Site)
  | active (cache : Cache Site) (key : Site) (focus : Focus)

inductive Transition (defs : Definitions) (program : Program Site) (query : Query) (root : Site)
    (bound : Nat) : State Site → State Site → Prop where
  | ordinary {before after} : Move program query root before after →
      Transition defs program query root bound (.ordinary before) (.ordinary after)
  | beginWork {cache : Cache Site} {key : Site} {current : Focus} : Eligible program query root key cache current →
      inversions current.route ≤ bound → Transition defs program query root bound
        (.ordinary (cache, none)) (.active cache key current)
  | cross {cache : Cache Site} {key : Site} {current later : Focus} : Shift defs current later → Transition defs program query root bound
      (.active cache key current) (.active cache key later)
  | resume {cache : Cache Site} {key : Site} {current : Focus} : Transition defs program query root bound
      (.active cache key current) (.ordinary (cache, some key))
  | finish {cache : Cache Site} {key : Site} {current : Focus} {word : Word} : Delivered defs current word → Transition defs program query root bound
      (.active cache key current) (.ordinary (save cache key (.num word), none))

def State.read : State Site → Cache Site
  | .ordinary cursor => cursor.1
  | .active read _ _ => read

def hybrid (defs : Definitions) (program : Program Site) (query : Query) (root : Site)
    (bound : Nat) (keys : List Site) : Machine (State Site) Site where
  read := State.read
  result state := query.run state.read root
  move := Transition defs program query root bound
  remaining state := match state with
    | .ordinary (_, none) => keys.length + bound + 2
    | .ordinary (_, some site) => keys.length - keys.idxOf site
    | .active _ _ focus => keys.length + inversions focus.route + 1

def Invariant (program : Program Site) (query : Query) (root : Site) (full : Cache Site) : State Site → Prop
  | .ordinary cursor => Valid program query root full cursor
  | .active read site focus => Extends read full ∧ Eligible program query root site read focus

variable {keys : List Site} {answer : Word}

private theorem consistent_after {next : Cache Site} (built : Built program full keys)
    (success : query.run full root = some answer) (compatible : Extends cache full)
    (step : Schedule.Step program query root cache next) : Extends next full := by
  cases step with
  | @publish _ dest layer _ request work =>
    have hit := (work.sound built compatible (request.present compatible (by simp [success]))).2.1
    intro other result found
    by_cases eq : other = dest
    · subst other; rw [hit]; simpa [save] using found
    · exact compatible (by simpa [save, eq] using found)

theorem hybrid_refines (defs : Definitions) (bound : Nat) (built : Built program full keys)
    (success : query.run full root = some answer) :
    Refines (hybrid defs program query root bound keys) program query root
      (Invariant program query root full) := by
  have ordinary := evaluator_refines built success
  constructor
  · exact fun _ _ _ result => result
  · intro state valid pending enabled
    cases state with
    | ordinary cursor =>
      obtain ⟨next, move⟩ := ordinary.progress cursor valid pending enabled
      exact ⟨_, Transition.ordinary move⟩
    | active => exact ⟨_, Transition.resume⟩
  · intro state next valid pending action
    change Transition defs program query root bound state next at action
    cases action with
    | @ordinary before after move =>
      obtain ⟨live, progress | ⟨same, less⟩⟩ := ordinary.simulate before after valid pending move
      · exact ⟨live, .inl progress⟩
      refine ⟨live, .inr ⟨same, ?_⟩⟩
      rcases before with ⟨read, _ | key⟩ <;> rcases after with ⟨out, _ | dest⟩ <;>
        simp only [hybrid, evaluator] at less ⊢ <;> omega
    | beginWork admitted small =>
      refine ⟨⟨valid.1, admitted⟩, .inr ⟨rfl, ?_⟩⟩
      simp only [hybrid]; omega
    | cross move =>
      refine ⟨⟨valid.1, valid.2.shift move⟩, .inr ⟨rfl, ?_⟩⟩
      have less := move.order.decreases.2.2
      simp only [hybrid]; omega
    | @resume read site focus =>
      obtain ⟨compatible, admitted⟩ := valid
      cases admitted with
      | ready _ aligned needed missing _ _ _ =>
        have start : Move program query root (read, none) (read, some site) :=
          .start pending (aligned.request needed) missing
        have initial : Valid program query root full (read, none) := ⟨compatible, by simp⟩
        refine ⟨(ordinary.simulate _ _ initial pending start).1, .inr ⟨rfl, ?_⟩⟩
        simp only [hybrid]; omega
    | @finish read site focus value delivery =>
      obtain ⟨compatible, admitted⟩ := valid
      have step := admitted.publish pending delivery
      exact ⟨⟨consistent_after built success compatible step, by simp⟩, .inl step⟩

theorem hybrid_terminates (defs : Definitions) (bound : Nat) (built : Built program full keys)
    (success : query.run full root = some answer) :
    Returns (hybrid defs program query root bound keys) answer (.ordinary (fun _ => none, none)) := by
  apply (hybrid_refines defs bound built success).termination built success _ rfl
  exact ⟨by intro site layer hit; contradiction, by simp⟩

end Pine.Advance
