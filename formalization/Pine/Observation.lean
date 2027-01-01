import Pine.Modal

namespace Pine

/-- One exposed constructor. The representation chooses how to name children. -/
inductive Layer (Site : Type) where
  | num (word : Word)
  | pair (tag : Nat) (left right : Site)

def Value.expose : Value → Option (Layer Value)
  | .num word => some (.num word)
  | .pair tag left right => some (.pair tag left right)

section Representation

variable {Site : Type} {expose : Site → Option (Layer Site)} {root : Site} {val : Value}

inductive Represents (expose : Site → Option (Layer Site)) : Site → Value → Prop where
  | num {site word} : expose site = some (.num word) → Represents expose site (.num word)
  | pair {site tag left right fst snd} : expose site = some (.pair tag left right) →
      Represents expose left fst → Represents expose right snd →
      Represents expose site (.pair tag fst snd)

theorem Value.represents (value : Value) : Represents Value.expose value value := by
  induction value with
  | num => exact .num rfl
  | pair _ _ _ fst snd => exact .pair rfl fst snd

inductive Query where
  | number
  | field (side : Side) (body : Query)
  | caseTag (tag : Nat) (yes no : Query)
  | arithmetic (op : Op) (flipped : Bool) (left right : Query)

/-- `none` is a shape mismatch or a missing site. A branch reads only the chosen arm. -/
def Query.run (expose : Site → Option (Layer Site)) (site : Site) : Query → Option Word
  | .number => match expose site with
    | some (.num word) => some word
    | _ => none
  | .field side body => match expose site with
    | some (.pair _ left right) => body.run expose (if side = .first then left else right)
    | _ => none
  | .caseTag expected yes no => match expose site with
    | some (.pair tag _ _) => if tag = expected then yes.run expose site else no.run expose site
    | _ => none
  | .arithmetic op flipped left right => do
    let first ← left.run expose site
    let second ← right.run expose site
    return op.apply flipped first second

theorem Represents.observe (repr : Represents expose root val) (query : Query) :
    query.run expose root = query.run Value.expose val := by
  induction query generalizing root val with
  | number => cases repr with
    | num found | pair found => simp [Query.run, found, Value.expose]
  | field side body ih =>
    cases repr with
    | num found => simp [Query.run, found, Value.expose]
    | pair found left right =>
      cases side <;> simp [Query.run, found, Value.expose, ih left, ih right]
  | caseTag tag yes no ihYes ihNo =>
    have yesEq := ihYes repr
    have noEq := ihNo repr
    cases repr with
    | num found | pair found => simp [Query.run, found, Value.expose, yesEq, noEq]
  | arithmetic op flipped left right ihLeft ihRight =>
    simp only [Query.run, ihLeft repr, ihRight repr]

theorem Represents.agree {Other : Type} {inspect : Other → Option (Layer Other)} {other : Other}
    (first : Represents expose root val) (second : Represents inspect other val) (query : Query) :
    query.run expose root = query.run inspect other :=
  (first.observe query).trans (second.observe query).symm

theorem Represents.redirect {other : Site} (proof : Represents expose root val)
    (same : expose other = expose root) : Represents expose other val := by
  cases proof with
  | num found => exact .num (same.trans found)
  | pair found left right => exact .pair (same.trans found) left right

end Representation

variable {size : Nat} {net : Net size} {src : Port size} {val : Value}

/-- Fuel bounds a single root-to-leaf path, including the intervening fans. -/
def Net.expose (net : Net size) : Port size × Nat → Option (Layer (Port size × Nat))
  | (_, 0) => none
  | (.main node, fuel + 1) => match net.agent node with
    | .num word => some (.num word)
    | .pair tag => do
      let left ← net.peer (.aux node .first)
      let right ← net.peer (.aux node .second)
      return .pair tag (left, fuel) (right, fuel)
    | _ => none
  | (.aux node _, fuel + 1) => match net.agent node with
    | .dup _ => do
      let input ← net.peer (.main node)
      net.expose (input, fuel)
    | _ => none
termination_by site => site.2

theorem Offers.represents (proof : Offers net src val) :
    ∃ bound, ∀ fuel ≥ bound, Represents net.expose (src, fuel) val := by
  induction proof with
  | num agent =>
    refine ⟨1, ?_⟩
    rintro (_ | fuel) enough
    · contradiction
    · apply Represents.num
      simp [Net.expose, agent]
  | pair agent first _ second _ ihLeft ihRight =>
    obtain ⟨lower, left⟩ := ihLeft
    obtain ⟨upper, right⟩ := ihRight
    refine ⟨max lower upper + 1, ?_⟩
    rintro (_ | fuel) enough
    · omega
    · refine .pair ?_ (left fuel (by omega)) (right fuel (by omega))
      simp [Net.expose, agent, first, second]
  | dup side agent wire _ ih =>
    obtain ⟨bound, input⟩ := ih
    refine ⟨bound + 1, ?_⟩
    rintro (_ | fuel) enough
    · omega
    · apply (input fuel (by omega)).redirect
      simp [Net.expose, agent, wire]

theorem Net.stable_observation (supply : net.Supplies src .stable) :
    ∃ value bound, Offers net src value ∧ ∀ fuel ≥ bound, ∀ query : Query,
      query.run net.expose (src, fuel) = query.run Value.expose value := by
  obtain ⟨value, proof⟩ := Net.stable_supply.mp supply
  obtain ⟨bound, repr⟩ := proof.represents
  exact ⟨value, bound, proof, fun fuel enough => (repr fuel enough).observe⟩

variable {next : Nat} {after : Net next} {defs : Definitions} {target : Port next}

/-- The bound can change after rewiring; it is independent of the query. -/
theorem Reduces.observe (steps : Reduces defs net src after target) (proof : Offers net src val)
    {Site : Type} {inspect : Site → Option (Layer Site)} {root : Site}
    (repr : Represents inspect root val) :
    ∃ bound, ∀ fuel ≥ bound, ∀ query : Query,
      query.run after.expose (target, fuel) = query.run inspect root := by
  obtain ⟨bound, later⟩ := (steps.offers proof).represents
  exact ⟨bound, fun fuel enough => (later fuel enough).agree repr⟩

theorem Net.modal_contraction {fan : Fin size} {label : Nat}
    (agent : net.agent fan = .dup label) (wire : net.peer (.main fan) = some src)
    (supply : net.Supplies src .stable) (side : Side)
    (steps : Reduces defs net (.aux fan side) after target) :
    ∃ bound, ∀ fuel ≥ bound, ∀ query : Query,
      query.run after.expose (target, fuel) = query.run net.expose (src, fuel) := by
  obtain ⟨_, proof⟩ := Net.stable_supply.mp supply
  obtain ⟨left, input⟩ := proof.represents
  obtain ⟨right, output⟩ := (steps.offers (.dup side agent wire proof)).represents
  refine ⟨max left right, ?_⟩
  intro fuel enough
  exact (output fuel (by omega)).agree (input fuel (by omega))

end Pine
