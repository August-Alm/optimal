import Pine.Inference
import Pine.Interaction

namespace Pine.Inference

variable {size total : Nat} {net : Net size} {whole : Net total}
    {inputs : Facts size} {port : Port size} {value : Value}

def Input (net : Net size) (dst : Port size) : Prop :=
  dst.polarity net.agent = some .neg ∧ net.peer dst = none

/-- Old wires survive; additional wires may connect the template's open ports. -/
structure Connection (net : Net size) (whole : Net total) where
  embed : Fin size → Fin total
  injective : ∀ {first second}, embed first = embed second → first = second
  agents : ∀ node, whole.agent (embed node) = net.agent node
  wires : ∀ {src dst}, net.peer src = some dst →
    whole.peer (src.rename embed) = some (dst.rename embed)

def Connection.Satisfies (link : Connection net whole) (inputs : Facts size) : Prop :=
  ∀ dst, Input net dst → inputs dst = true → ∃ val, Receives whole (dst.rename link.embed) val

theorem Connection.sound (link : Connection net whole) (provided : link.Satisfies inputs)
    (inferred : solve net inputs port = true) : ∃ val, Offers whole (port.rename link.embed) val := by
  unfold solve at inferred
  generalize (ports size).length = count at inferred
  induction count generalizing port with
  | zero => contradiction
  | succ count ih =>
    have receive (dst : Port size) (neg : dst.polarity net.agent = some .neg)
        (evidence : read net inputs (rounds net inputs count) dst = true) :
        ∃ val, Receives whole (dst.rename link.embed) val := by
      unfold read at evidence
      cases wire : net.peer dst with
      | none => exact provided dst ⟨neg, wire⟩ (by simpa [wire] using evidence)
      | some src =>
        obtain ⟨val, offer⟩ := ih (port := src) (by simpa [wire] using evidence)
        exact ⟨val, _, link.wires wire, offer⟩
    cases port with
    | main node =>
      cases agent : net.agent node <;> simp [rounds, transfer, agent] at inferred
      case num word => exact ⟨.num word, .num ((link.agents node).trans agent)⟩
      case pair tag =>
        have neg (side : Side) : Port.polarity net.agent (.aux node side) = some .neg := by
          simp [Port.polarity, agent, Agent.aux]
        obtain ⟨fst, _, left, first⟩ := receive _ (neg .first) inferred.1
        obtain ⟨snd, _, right, second⟩ := receive _ (neg .second) inferred.2
        exact ⟨.pair tag fst snd, .pair ((link.agents node).trans agent) left first right second⟩
    | aux node side =>
      cases agent : net.agent node <;> simp [rounds, transfer, agent] at inferred
      obtain ⟨val, _, wire, offer⟩ := receive (.main node)
        (by simp [Port.polarity, agent, Agent.principal]) inferred
      exact ⟨val, .dup side ((link.agents node).trans agent) wire offer⟩

theorem complete (proof : Offers net port value) (inputs : Facts size) : solve net inputs port = true := by
  induction proof with
  | num agent =>
    rw [← fixed net inputs]
    simp [transfer, agent]
  | pair agent left _ right _ first second =>
    rw [← fixed net inputs]
    simp [transfer, agent, read, left, right, first, second]
  | dup side agent wire _ ih =>
    rw [← fixed net inputs]
    simp [transfer, agent, read, wire, ih]

def empty : Facts size := fun _ => false

theorem offers_iff : solve net empty port = true ↔ ∃ val, Offers net port val := by
  constructor
  · let identity : Connection net net := ⟨id, fun equal => equal, fun _ => rfl,
      by intro src dst wire; cases src <;> cases dst <;> exact wire⟩
    intro inferred
    have result := identity.sound (inputs := empty) (by intro _ _ absent; contradiction) inferred
    cases port <;> exact result
  · rintro ⟨_, proof⟩
    exact complete proof empty

def stable (net : Net size) (port : Port size) : Bool :=
  solve net empty port || read net empty (solve net empty) port

theorem stable_iff : stable net port = true ↔ net.Stable port := by
  unfold stable
  rw [Bool.or_eq_true, offers_iff]
  constructor
  · rintro (⟨val, offer⟩ | received)
    · exact ⟨val, .inl offer⟩
    · unfold read at received
      cases wire : net.peer port with
      | none => simp [wire, empty] at received
      | some src =>
        obtain ⟨val, offer⟩ := (offers_iff (net := net) (port := src)).mp (by simpa [wire] using received)
        exact ⟨val, .inr ⟨src, wire, offer⟩⟩
  · rintro ⟨val, offer | ⟨src, wire, proof⟩⟩
    · exact .inl ⟨val, offer⟩
    · right; simp [read, wire, complete proof empty]

end Pine.Inference
