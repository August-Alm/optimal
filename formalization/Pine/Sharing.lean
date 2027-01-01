import Pine.Contraction
import Pine.Operational

namespace Pine

variable {size : Nat} {net : Net size} {fan : Fin size} {label addr : Nat}
    {heap : Heap} {port : Port size} {value observed : Value}

/-- The cut fan's outputs are terminals. Both read `addr`, with no premise
    about the producer on the other side of the cut. -/
inductive Shared (net : Net size) (fan : Fin size) (heap : Heap) (addr : Nat) :
    Port size → Value → Prop where
  | read {val} (side : Side) : Reads heap addr val → Shared net fan heap addr (.aux fan side) val
  | num {node word} : net.agent node = .num word → Shared net fan heap addr (.main node) (.num word)
  | pair {node tag left right fst snd} :
      net.agent node = .pair tag →
      net.peer (.aux node .first) = some left → Shared net fan heap addr left fst →
      net.peer (.aux node .second) = some right → Shared net fan heap addr right snd →
      Shared net fan heap addr (.main node) (.pair tag fst snd)
  | dup {node identity input val} (side : Side) : node ≠ fan →
      net.agent node = .dup identity → net.peer (.main node) = some input →
      Shared net fan heap addr input val → Shared net fan heap addr (.aux node side) val

theorem contraction (agent : net.agent fan = .dup label)
    (input : Receives net (.main fan) value) (stored : Reads heap addr value) :
    Shared net fan heap addr port observed ↔ Offers net port observed := by
  have output (side : Side) : Offers net (.aux fan side) value := by
    obtain ⟨_, wire, proof⟩ := input
    exact .dup side agent wire proof
  constructor
  · intro proof
    induction proof with
    | read side read => rw [read.unique stored]; exact output side
    | num number => exact .num number
    | pair data left _ right _ fst snd => exact .pair data left fst right snd
    | dup side _ fanAgent wire _ ih => exact .dup side fanAgent wire ih
  · intro proof
    induction proof with
    | num number => exact .num number
    | pair data left _ right _ fst snd => exact .pair data left fst right snd
    | @dup node identity src val side fanAgent wire original ih =>
      by_cases same : node = fan
      · subst node
        have equal := (Offers.dup side fanAgent wire original).unique (output side)
        exact .read side (equal.symm ▸ stored)
      · exact .dup side same fanAgent wire ih

theorem snapshot_contraction (agent : net.agent fan = .dup label)
    (input : Receives net (.main fan) value) (initial : Heap) :
    let snapshot := initial.store value
    ∀ site val, Shared net fan snapshot.1 snapshot.2 site val ↔ Offers net site val := by
  intro snapshot site val
  exact contraction agent input (initial.store_correct value).2

theorem Shared.output (side : Side) :
    Shared net fan heap addr (.aux fan side) observed ↔ Reads heap addr observed := by
  constructor
  · intro proof
    cases proof with
    | read _ read => exact read
    | dup _ different => exact False.elim (different rfl)
  · exact .read side

variable {next : Nat} {after : Net next} {defs : Definitions}

/-- Compare the one shared address with either physical copy, even after
    further reductions that retain the chosen observation port. -/
theorem Step.contraction (step : Step defs net after)
    (agent : net.agent step.cut.neg = .dup label)
    (input : Receives net (.main step.cut.neg) value) (stored : Reads heap addr value)
    (side : Side) :
    ∃ node, step.image (.aux step.cut.neg side) = some (.main node) ∧
      ∀ {count : Nat} {later : Net count} {target : Port count},
        Reduces defs after (.main node) later target → ∀ val,
          Shared net step.cut.neg heap addr (.aux step.cut.neg side) val ↔ Offers later target val := by
  obtain ⟨copy, mapped⟩ := step.copy_residual agent input side
  refine ⟨copy, mapped, ?_⟩
  intro count later target steps val
  have offer := (Pine.contraction agent input stored).mp (Shared.read side stored)
  have preserved := steps.offers (step.offers mapped offer)
  rw [Shared.output]
  constructor
  · intro read
    rw [read.unique stored]
    exact preserved
  · intro evidence
    rw [evidence.unique preserved]
    exact stored

end Pine
