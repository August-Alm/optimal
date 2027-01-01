import Pine.Observation

namespace Pine

variable {size : Nat} {net : Net size} {port : Port size} {value other : Value}

theorem Offers.unique (first : Offers net port value) (second : Offers net port other) :
    value = other := by
  induction first generalizing other with
  | num agent =>
    cases second with
    | num literal => rw [agent] at literal; cases literal; rfl
    | pair data => rw [agent] at data; cases data
  | pair agent left _ right _ ihLeft ihRight =>
    cases second with
    | num literal => rw [agent] at literal; cases literal
    | pair data firstWire fst secondWire snd =>
      rw [agent] at data
      rw [left] at firstWire
      rw [right] at secondWire
      cases data
      cases firstWire
      cases secondWire
      rw [ihLeft fst, ihRight snd]
  | dup side _ wire _ ih =>
    cases second with
    | dup _ _ connection evidence =>
      rw [wire] at connection
      cases connection
      exact ih evidence

/-- Only immutable data and addresses, never ports of a reducing net. -/
inductive Cell where
  | num (word : Word)
  | pair (tag left right : Nat)

abbrev Heap := Array Cell

inductive Reads (heap : Heap) : Nat → Value → Prop where
  | num {addr word} : heap[addr]? = some (.num word) → Reads heap addr (.num word)
  | pair {addr tag left right fst snd} : heap[addr]? = some (.pair tag left right) →
      Reads heap left fst → Reads heap right snd → Reads heap addr (.pair tag fst snd)

variable {heap : Heap} {addr : Nat}

def Heap.expose (heap : Heap) (address : Nat) : Option (Layer Nat) :=
  match heap[address]? with
  | some (.num word) => some (.num word)
  | some (.pair tag left right) => some (.pair tag left right)
  | none => none

theorem Reads.represents (proof : Reads heap addr value) : Represents heap.expose addr value := by
  induction proof with
  | num found => exact .num (by simp [Heap.expose, found])
  | pair found _ _ left right => exact .pair (by simp [Heap.expose, found]) left right

theorem Reads.unique (first : Reads heap addr value) (second : Reads heap addr other) :
    value = other := by
  induction first generalizing other with
  | num cell =>
    cases second with
    | num literal => rw [cell] at literal; cases literal; rfl
    | pair data => rw [cell] at data; cases data
  | pair cell _ _ ihLeft ihRight =>
    cases second with
    | num literal => rw [cell] at literal; cases literal
    | pair data fst snd =>
      rw [cell] at data
      cases data
      rw [ihLeft fst, ihRight snd]

def Heap.Extends (later earlier : Heap) : Prop :=
  ∀ {root val}, Reads earlier root val → Reads later root val

theorem Heap.push_extends (heap : Heap) (cell : Cell) : Heap.Extends (heap.push cell) heap := by
  have keep {index : Nat} {old : Cell} (found : heap[index]? = some old) :
      (heap.push cell)[index]? = some old := by
    obtain ⟨bound, _⟩ := Array.getElem?_eq_some_iff.mp found
    simp [Array.getElem?_push, Nat.ne_of_lt bound, found]
  intro root val proof
  induction proof with
  | num found => exact .num (keep found)
  | pair found _ _ left right => exact .pair (keep found) left right

def Heap.store (heap : Heap) : Value → Heap × Nat
  | .num word => (heap.push (.num word), heap.size)
  | .pair tag left right =>
    let (first, leftAddr) := Heap.store heap left
    let (second, rightAddr) := Heap.store first right
    (second.push (.pair tag leftAddr rightAddr), second.size)

theorem Heap.store_correct (heap : Heap) (val : Value) :
    Heap.Extends (Heap.store heap val).1 heap ∧ Reads (Heap.store heap val).1 (Heap.store heap val).2 val := by
  induction val generalizing heap with
  | num word => exact ⟨Heap.push_extends heap _, .num Array.getElem?_push_size⟩
  | pair tag left right ihLeft ihRight =>
    obtain ⟨keepLeft, readLeft⟩ := ihLeft heap
    obtain ⟨keepRight, readRight⟩ := ihRight (Heap.store heap left).1
    let second := (Heap.store (Heap.store heap left).1 right).1
    let root := Cell.pair tag (Heap.store heap left).2 (Heap.store (Heap.store heap left).1 right).2
    have keepRoot : Heap.Extends (second.push root) second := Heap.push_extends second root
    exact ⟨fun earlier => keepRoot (keepRight (keepLeft earlier)),
      .pair Array.getElem?_push_size (keepRoot (keepRight readLeft)) (keepRoot readRight)⟩

/-- Store once, then compare any tracked reduct with the original snapshot. -/
theorem Net.snapshot_representation (supply : net.Supplies port .stable) (initial : Heap) :
    ∃ snapshot root, Heap.Extends snapshot initial ∧
      ∀ {count : Nat} {later : Net count} {target : Port count} {defs : Definitions},
        Reduces defs net port later target → ∃ bound, ∀ fuel ≥ bound, ∀ query : Query,
          query.run later.expose (target, fuel) = query.run snapshot.expose root := by
  obtain ⟨val, proof⟩ := Net.stable_supply.mp supply
  obtain ⟨extendsHeap, stored⟩ := initial.store_correct val
  refine ⟨(initial.store val).1, (initial.store val).2, extendsHeap, ?_⟩
  intro count later target defs steps
  exact steps.observe proof stored.represents

end Pine
