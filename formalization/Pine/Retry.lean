import Pine.Hybrid

namespace Pine.Advance

open Schedule

variable {Site : Type} [DecidableEq Site] {program : Program Site} {query : Query} {root : Site}
  {full : Cache Site} {keys : List Site} {answer : Word}

abbrev Saved (Site : Type) := Nat × State Site

theorem route_bound (route : List Hop) : inversions route ≤ route.length * (fields route).length := by
  induction route with
  | nil => simp [inversions]
  | cons hop rest ih =>
    cases hop with
    | field =>
      simp only [inversions, fields, List.length_cons]
      exact Nat.le_trans ih (Nat.mul_le_mul (Nat.le_succ _) (Nat.le_succ _))
    | fan =>
      simp only [fields, inversions, List.length_cons, Nat.succ_mul]; omega

def routeLimit : Nat := 65536 * 512

inductive Retry (defs : Definitions) (program : Program Site) (query : Query) (root : Site)
    (bound : Nat) : Saved Site → Saved Site → Prop where
  | ordinary {credit before after} : Move program query root before after →
      Retry defs program query root bound (credit, .ordinary before) (credit, .ordinary after)
  | admit {credit cache key current} : Eligible program query root key cache current →
      inversions current.route ≤ bound → Retry defs program query root bound
        (credit + 1, .ordinary (cache, none)) (credit, .active cache key current)
  | cross {credit cache key current later} : Shift defs current later → Retry defs program query root bound
      (credit, .active cache key current) (credit, .active cache key later)
  | pending {credit cache key current} : Retry defs program query root bound
      (credit, .active cache key current) (credit, .ordinary (cache, none))
  | finish {credit cache key current word} : Delivered defs current word → Retry defs program query root bound
      (credit, .active cache key current) (credit, .ordinary (save cache key (.num word), none))

theorem admit_route {defs : Definitions} {credit : Nat} {cache : Cache Site} {key : Site} {focus : Focus}
    (eligible : Eligible program query root key cache focus)
    (fuel : focus.route.length ≤ 65536) (depth : (fields focus.route).length ≤ 512) :
    Retry defs program query root routeLimit (credit + 1, .ordinary (cache, none))
      (credit, .active cache key focus) :=
  .admit eligible (Nat.le_trans (route_bound _) (Nat.mul_le_mul fuel depth))

def savedFan (defs : Definitions) (program : Program Site) (query : Query) (root : Site)
    (bound : Nat) (keys : List Site) : Machine (Saved Site) Site where
  read state := state.2.read
  result state := query.run state.2.read root
  move := Retry defs program query root bound
  remaining state := state.1 * (bound + 2) + match state.2 with
    | .ordinary cursor => (evaluator program query root keys).remaining cursor
    | .active _ _ focus => keys.length + inversions focus.route + 2

theorem retry_refines (defs : Definitions) (bound : Nat) (built : Built program full keys)
    (success : query.run full root = some answer) :
    Refines (savedFan defs program query root bound keys) program query root
      (fun state => Invariant program query root full state.2) := by
  have ordinary := evaluator_refines built success
  have physical := hybrid_refines defs bound built success
  constructor
  · exact fun _ _ _ result => result
  · rintro ⟨credit, state⟩ valid pending enabled
    cases state with
    | ordinary cursor =>
      obtain ⟨next, move⟩ := ordinary.progress cursor valid pending enabled
      exact ⟨_, Retry.ordinary move⟩
    | active => exact ⟨_, Retry.pending⟩
  · intro state next valid pending action
    change Retry defs program query root bound state next at action
    cases action with
    | @ordinary credit before after move =>
      obtain ⟨live, progress | ⟨same, less⟩⟩ := ordinary.simulate before after valid pending move
      · exact ⟨live, .inl progress⟩
      · exact ⟨live, .inr ⟨same, Nat.add_lt_add_left less _⟩⟩
    | admit admitted small =>
      refine ⟨⟨valid.1, admitted⟩, .inr ⟨rfl, ?_⟩⟩
      simp only [savedFan, evaluator, Nat.succ_mul]; omega
    | cross move =>
      refine ⟨⟨valid.1, valid.2.shift move⟩, .inr ⟨rfl, ?_⟩⟩
      have less := move.order.decreases.2.2
      simp only [savedFan]; omega
    | pending =>
      refine ⟨⟨valid.1, by simp⟩, .inr ⟨rfl, ?_⟩⟩
      simp only [savedFan, evaluator]; omega
    | @finish credit read site focus word delivery =>
      have live := (physical.simulate (.active read site focus) _ valid pending (.finish delivery)).1
      exact ⟨live, .inl (valid.2.publish pending delivery)⟩

theorem retry_terminates (defs : Definitions) (bound credits : Nat) (built : Built program full keys)
    (success : query.run full root = some answer) :
    Returns (savedFan defs program query root bound keys) answer (credits, .ordinary (fun _ => none, none)) := by
  apply (retry_refines defs bound built success).termination built success _ rfl
  exact ⟨by intro site layer hit; contradiction, by simp⟩

theorem gated_numeric (defs : Definitions) (built : Built program full keys)
    (success : query.run full root = some answer) :
    Returns (savedFan defs program query root routeLimit keys) answer
      (65536, .ordinary (fun _ => none, none)) :=
  retry_terminates defs routeLimit 65536 built success

end Pine.Advance
