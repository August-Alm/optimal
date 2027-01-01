import Pine.Net

namespace Pine

inductive Mode where
  | ordinary | stable
  deriving DecidableEq, Repr

structure PortType where
  pol : Polarity
  mode : Mode
  deriving DecidableEq, Repr

def PortType.dual (ty : PortType) : PortType := { ty with pol := ty.pol.dual }

@[simp] theorem PortType.dual_dual (ty : PortType) : ty.dual.dual = ty := by
  simp [dual]

/-- A finite observation, not a runtime heap address or an OptML type. -/
inductive Value where
  | num (word : Word)
  | pair (tag : Nat) (left right : Value)
  deriving Repr

variable {size : Nat} {net : Net size} {src dst : Port size} {value : Value}

/-- Evidence at a positive port. No rule traverses a pending computation.
    A fan forwards evidence; a cycle by itself cannot supply a finite derivation. -/
inductive Offers (net : Net size) : Port size → Value → Prop where
  | num {node word} : net.agent node = .num word → Offers net (.main node) (.num word)
  | pair {node tag left right fst snd} :
      net.agent node = .pair tag →
      net.peer (.aux node .first) = some left → Offers net left fst →
      net.peer (.aux node .second) = some right → Offers net right snd →
      Offers net (.main node) (.pair tag fst snd)
  | dup {node label input val} (side : Side) :
      net.agent node = .dup label → net.peer (.main node) = some input →
      Offers net input val → Offers net (.aux node side) val

theorem Offers.positive (proof : Offers net src value) : src.polarity net.agent = some .pos := by
  cases proof <;> simp_all [Port.polarity, Agent.principal, Agent.aux]

def Receives (net : Net size) (dst : Port size) (value : Value) : Prop :=
  ∃ src, net.peer dst = some src ∧ Offers net src value

theorem Receives.negative (proof : Receives net dst value) : dst.polarity net.agent = some .neg := by
  obtain ⟨src, wire, evidence⟩ := proof
  obtain ⟨pol, atSrc, atDst⟩ := net.opposite (net.reciprocal wire)
  rw [evidence.positive] at atSrc
  cases atSrc
  exact atDst

theorem dup_outputs {node : Fin size} {label : Nat} (fan : net.agent node = .dup label)
    (input : Receives net (.main node) value) :
    Offers net (.aux node .first) value ∧ Offers net (.aux node .second) value := by
  obtain ⟨_, wire, evidence⟩ := input
  exact ⟨.dup .first fan wire evidence, .dup .second fan wire evidence⟩

def Net.Stable (net : Net size) (port : Port size) : Prop :=
  ∃ val, Offers net port val ∨ Receives net port val

theorem Net.stable_peer (wire : net.peer src = some dst) (stable : net.Stable src) :
    net.Stable dst := by
  obtain ⟨val, given | taken⟩ := stable
  · exact ⟨val, .inr ⟨src, net.reciprocal wire, given⟩⟩
  · obtain ⟨other, connected, evidence⟩ := taken
    rw [wire] at connected
    cases connected
    exact ⟨val, .inl evidence⟩

/-- The strongest mode justified by the present net. Missing sockets have no type. -/
noncomputable def Net.typeOf (net : Net size) (port : Port size) : Option PortType := by
  classical
  exact (port.polarity net.agent).map fun pol =>
    ⟨pol, if net.Stable port then .stable else .ordinary⟩

theorem Net.wire_dual (wire : net.peer src = some dst) :
    net.typeOf dst = (net.typeOf src).map PortType.dual := by
  obtain ⟨pol, left, right⟩ := net.opposite wire
  have same : net.Stable dst ↔ net.Stable src :=
    ⟨stable_peer (net.reciprocal wire), stable_peer wire⟩
  by_cases stable : net.Stable src
  · simp [typeOf, left, right, stable, same.mpr stable, PortType.dual]
  · have absent : ¬net.Stable dst := fun proof => stable (same.mp proof)
    simp [typeOf, left, right, stable, absent, PortType.dual]

end Pine
