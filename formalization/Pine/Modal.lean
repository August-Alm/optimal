import Pine.Refinement

namespace Pine

/-- A producer's guarantee discharges a consumer's requirement. -/
def Mode.Meets (guarantee requirement : Mode) : Prop :=
  requirement = .stable → guarantee = .stable

theorem Mode.Meets.trans {strong mid weak : Mode} (first : strong.Meets mid)
    (second : mid.Meets weak) : strong.Meets weak := fun required => first (second required)

/-- Substitution of interfaces, distinct from refinement of current evidence. -/
def PortType.Subtype (impl spec : PortType) : Prop :=
  impl.pol = spec.pol ∧ match impl.pol with
    | .pos => impl.mode.Meets spec.mode
    | .neg => spec.mode.Meets impl.mode

theorem PortType.Subtype.refl (ty : PortType) : ty.Subtype ty := by
  exact ⟨rfl, by cases ty.pol <;> exact id⟩

theorem PortType.Subtype.trans {first mid last : PortType} (one : first.Subtype mid)
    (two : mid.Subtype last) : first.Subtype last := by
  obtain ⟨sign, left⟩ := one
  obtain ⟨sign', right⟩ := two
  refine ⟨sign.trans sign', ?_⟩
  rw [← sign] at right
  cases pol : first.pol <;> rw [pol] at left right
  · exact Mode.Meets.trans left right
  · exact Mode.Meets.trans right left

theorem PortType.dual_subtype (impl spec : PortType) :
    impl.dual.Subtype spec.dual ↔ spec.Subtype impl := by
  obtain ⟨pol, guarantee⟩ := impl
  obtain ⟨sign, requirement⟩ := spec
  cases pol <;> cases sign <;> simp [Subtype, dual, Polarity.dual]

theorem stable_subsumption : PortType.Subtype ⟨.pos, .stable⟩ ⟨.pos, .ordinary⟩ :=
  ⟨rfl, fun _ => rfl⟩

theorem ordinary_consumer : PortType.Subtype ⟨.neg, .ordinary⟩ ⟨.neg, .stable⟩ :=
  ⟨rfl, fun _ => rfl⟩

variable {size next : Nat} {net : Net size} {after : Net next} {defs : Definitions}
    {src dst : Port size} {target : Port next} {requirement : Mode}

/-- The requirement is supplied by the client, not inferred from the wire. -/
def Net.Supplies (net : Net size) (port : Port size) (requirement : Mode) : Prop :=
  ∃ actual, net.typeOf port = some actual ∧ actual.Subtype ⟨.pos, requirement⟩

theorem Net.subsumption {weaker : Mode} (supply : net.Supplies src requirement)
    (relax : requirement.Meets weaker) : net.Supplies src weaker := by
  obtain ⟨actual, typed, sub⟩ := supply
  exact ⟨actual, typed, sub.trans ⟨rfl, relax⟩⟩

theorem Net.stable_supply : net.Supplies src .stable ↔ ∃ val, Offers net src val := by
  constructor
  · rintro ⟨actual, typed, signature⟩
    unfold typeOf at typed
    obtain ⟨pol, sign, rfl⟩ := Option.map_eq_some_iff.mp typed
    obtain ⟨rfl, strong⟩ := signature
    have stable : net.Stable src := by
      by_cases present : net.Stable src
      · exact present
      · simp [present, Mode.Meets] at strong
    obtain ⟨val, offer | received⟩ := stable
    · exact ⟨val, offer⟩
    · rw [received.negative] at sign
      contradiction
  · rintro ⟨val, offer⟩
    have stable : net.Stable src := ⟨val, .inl offer⟩
    exact ⟨⟨.pos, .stable⟩, by simp [typeOf, offer.positive, stable], .refl _⟩

theorem Net.stable_wire (wire : net.peer dst = some src) :
    net.Supplies src .stable ↔ ∃ val, Receives net dst val := by
  rw [stable_supply]
  constructor
  · rintro ⟨val, offer⟩
    exact ⟨val, src, wire, offer⟩
  · rintro ⟨val, other, connected, offer⟩
    rw [wire] at connected
    cases connected
    exact ⟨val, offer⟩

theorem Reduces.supplies (steps : Reduces defs net src after target)
    (supply : net.Supplies src requirement) : after.Supplies target requirement := by
  obtain ⟨old, typed, sub⟩ := supply
  obtain ⟨new, result, sign, stable⟩ := steps.preservation typed
  refine ⟨new, result, PortType.Subtype.trans ?_ sub⟩
  exact ⟨sign, by rw [sign, sub.1]; exact stable⟩

end Pine
