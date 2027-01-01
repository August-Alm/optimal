import Pine.Sharing
import Pine.Case
import Pine.Separation
import Pine.Certification
import Pine.Summary

namespace Pine.Examples

private def source (ready : Bool) : Fin 3 → Agent
  | 0 => if ready then .num 7 else .ref 0
  | 1 => .dup 42
  | 2 => .pair 0

private def wiring : Port 3 → Option (Port 3)
  | .main 0 => some (.main 1)
  | .main 1 => some (.main 0)
  | .aux 1 side => some (.aux 2 side)
  | .aux 2 side => some (.aux 1 side)
  | _ => none

/-- Both fields of a pair share one producer through a labelled fan. -/
def shared (ready : Bool) : Net 3 where
  agent := source ready
  peer := wiring
  reciprocal := by
    intro src dst wire
    match src with
    | .main 0 | .main 1 | .aux 1 _ | .aux 2 _ => cases wire; rfl
    | .main 2 | .aux 0 _ => contradiction
  opposite := by
    intro src dst wire
    match src with
    | .main 0 => cases wire; exact ⟨.pos, by cases ready <;> rfl, rfl⟩
    | .main 1 => cases wire; exact ⟨.neg, rfl, by cases ready <;> rfl⟩
    | .aux 1 side => cases wire; exact ⟨.pos, by cases side <;> rfl, by cases side <;> rfl⟩
    | .aux 2 side => cases wire; exact ⟨.neg, by cases side <;> rfl, by cases side <;> rfl⟩
    | .main 2 | .aux 0 _ => contradiction

theorem shared_number : Offers (shared true) (.main 2) (.pair 0 (.num 7) (.num 7)) := by
  have input : Receives (shared true) (.main 1) (.num 7) :=
    ⟨.main 0, rfl, .num rfl⟩
  obtain ⟨left, right⟩ := dup_outputs (node := 1) (label := 42) rfl input
  exact .pair rfl rfl left rfl right

theorem pending_reference : ¬(shared false).Stable (.main 2) := by
  rintro ⟨val, offered | received⟩
  · cases offered with
    | num agent => contradiction
    | pair _ wire first _ _ =>
      cases wire
      cases first with
      | dup _ _ connection proof =>
        cases connection
        cases proof <;> contradiction
  · obtain ⟨_, wire, _⟩ := received
    contradiction

example : Op.eval .add (Op.eval .sub 0 1) 1 = 0 := by decide

private def copyIndex : Side → Fin 3
  | .first => 0
  | .second => 1

private def copiedWiring : Port 3 → Option (Port 3)
  | .main 0 => some (.aux 2 .first)
  | .main 1 => some (.aux 2 .second)
  | .aux 2 side => some (.main (copyIndex side))
  | _ => none

def copied : Net 3 where
  agent := fun node => if node = 2 then .pair 0 else .num 7
  peer := copiedWiring
  reciprocal := by
    intro src dst wire
    match src with
    | .main 0 | .main 1 => cases wire; rfl
    | .aux 2 side => cases wire; cases side <;> rfl
    | .main 2 | .aux 0 _ | .aux 1 _ => contradiction
  opposite := by
    intro src dst wire
    match src with
    | .main 0 | .main 1 => cases wire; exact ⟨.pos, rfl, rfl⟩
    | .aux 2 side => cases wire; cases side <;> exact ⟨.neg, rfl, rfl⟩
    | .main 2 | .aux 0 _ | .aux 1 _ => contradiction

private def copyCut : Cut 3 3 :=
  ⟨1, 0, fun side => some (.main (copyIndex side)), fun _ => none⟩

private def retainPair (node : Fin 3) : Option (Fin 3) := if node = 2 then some 2 else none

private theorem directRoute {src dst} : Route (shared true) copyCut src dst ↔
    (shared true).peer src = some dst := by
  refine ⟨?_, Route.wire⟩
  intro route
  cases route with
  | wire connected => exact connected
  | across annihilate =>
    change Annihilate (.dup 42) (.num 7) at annihilate
    cases annihilate

def copyStep : Step (fun _ => none) (shared true) copied where
  cut := copyCut
  active := ⟨rfl, rfl⟩
  extra := none
  fresh := [0, 1]
  rule := .copy (label := 42) (word := 7) copyIndex rfl rfl
    (by intro side; cases side <;> rfl) (fun _ => rfl) rfl
  keep := retainPair
  removed := by decide
  unchanged := by decide
  injective := by decide
  distinct := by decide
  partition := by decide
  wiring := by
    intro src target mapped other
    simp only [directRoute]
    match src with
    | .main 0 | .main 1 | .aux 0 _ => contradiction
    | .main 2 => cases mapped; simp [copied, copiedWiring, shared, wiring]
    | .aux 1 side | .aux 2 side =>
      cases mapped
      cases side <;> simp [copied, copiedWiring, shared, wiring, Cut.image, copyCut, retainPair, copyIndex]

theorem copied_number : Offers copied (.main 2) (.pair 0 (.num 7) (.num 7)) :=
  copyStep.offers (src := .main 2) rfl shared_number

theorem one_cell_contraction (val : Value) :
    Shared (shared true) 1 #[.num 7] 0 (.main 2) val ↔ Offers copied (.main 2) val := by
  have input : Receives (shared true) (.main 1) (.num 7) := ⟨.main 0, rfl, .num rfl⟩
  have stored : Reads #[.num 7] 0 (.num 7) := .num rfl
  rw [contraction (label := 42) rfl input stored]
  constructor
  · exact copyStep.offers (src := .main 2) rfl
  · intro proof
    rw [proof.unique copied_number]
    exact shared_number

example : Shared (shared true) 1 #[.num 7] 0 (.main 2) (.pair 0 (.num 7) (.num 7)) :=
  .pair rfl rfl (.read .first (.num rfl)) rfl (.read .second (.num rfl))

example : (Heap.store #[] (.pair 3 (.num 1) (.pair 4 (.num 2) (.num 3)))).2 = 4 := by
  decide

example : (shared true).Supplies (.main 2) .ordinary := by
  have stable : (shared true).Supplies (.main 2) .stable :=
    Net.stable_supply.mpr ⟨_, shared_number⟩
  exact Net.subsumption stable (fun _ => rfl)

example : ¬(shared false).Supplies (.main 2) .stable := by
  intro supply
  obtain ⟨val, offer⟩ := Net.stable_supply.mp supply
  exact pending_reference ⟨val, .inl offer⟩

def sumFields : Query :=
  .caseTag 0 (.arithmetic .add false (.field .first .number) (.field .second .number)) .number

  example : Direct.eval (Heap.expose #[.num 7]) .add false
    (Direct.dup 0 .first) (Direct.dup 0 .second) = some 14 := by decide

  example : (Direct.start (Heap.expose #[.num 3]) .sub true 0).bind
    (fun pending => pending.resume Value.expose (.num 8)) = some 5 := by decide

  example : Direct.start Value.expose .mul false (.pair 0 (.num 1) (.num 2)) = none := by
    rfl

example : sumFields.run (shared true).expose (.main 2, 3) = some 14 := by decide +kernel
example : sumFields.run copied.expose (.main 2, 2) = some 14 := by decide +kernel
example : sumFields.run (shared false).expose (.main 2, 3) = none := by decide +kernel
example : sumFields.run (Heap.expose #[.num 7, .pair 0 0 0]) 1 = some 14 := by decide

example : (Query.arithmetic .sub true (.field .first .number) (.field .second .number)).run
    (Heap.expose #[.num 3, .num 8, .pair 0 0 1]) 2 = some 5 := by decide

namespace Binary

private def input : Fin 6 → Agent
  | 0 => .case2
  | 1 => .pair 2
  | 2 => .num 3
  | 3 => .num 8
  | 4 => .pair 0
  | _ => .erase

private def output : Fin 8 → Agent
  | 0 => .select
  | 1 => .app
  | 2 => .num 3
  | 3 => .num 8
  | 4 => .pair 0
  | 6 => .pair 0
  | _ => .erase

private def oldWire : Port 6 → Option (Port 6)
  | .main 0 => some (.main 1)
  | .main 1 => some (.main 0)
  | .main 2 => some (.aux 1 .first)
  | .main 3 => some (.aux 1 .second)
  | .main 4 => some (.aux 0 .first)
  | .main 5 => some (.aux 0 .second)
  | .aux 0 .first => some (.main 4)
  | .aux 0 .second => some (.main 5)
  | .aux 1 .first => some (.main 2)
  | .aux 1 .second => some (.main 3)
  | _ => none

private def newWire : Port 8 → Option (Port 8)
  | .main 0 => some (.main 4)
  | .main 1 => some (.aux 0 .second)
  | .main 2 => some (.aux 6 .first)
  | .main 3 => some (.aux 6 .second)
  | .main 4 => some (.main 0)
  | .main 5 => some (.aux 1 .second)
  | .main 6 => some (.aux 1 .first)
  | .main 7 => some (.aux 0 .first)
  | .aux 0 .first => some (.main 7)
  | .aux 0 .second => some (.main 1)
  | .aux 1 .first => some (.main 6)
  | .aux 1 .second => some (.main 5)
  | .aux 6 .first => some (.main 2)
  | .aux 6 .second => some (.main 3)
  | _ => none

private theorem ports {size : Nat} {pred : Port size → Prop}
    (all : ∀ node, pred (.main node) ∧ pred (.aux node .first) ∧ pred (.aux node .second)) :
    ∀ port, pred port := by
  rintro (node | ⟨node, _ | _⟩)
  · exact (all node).1
  · exact (all node).2.1
  · exact (all node).2.2

private def checked {size : Nat} (agents : Fin size → Agent) (wire : Port size → Option (Port size))
    (valid : ∀ src, (match wire src with
      | none => true
      | some dst => decide (wire dst = some src ∧
          ((src.polarity agents = some .pos ∧ dst.polarity agents = some .neg) ∨
           (src.polarity agents = some .neg ∧ dst.polarity agents = some .pos)))) = true) : Net size where
  agent := agents
  peer := wire
  reciprocal := by
    intro src dst link
    have fact := valid src
    simp only [link, decide_eq_true_eq] at fact
    exact fact.1
  opposite := by
    intro src dst link
    have fact := valid src
    simp only [link, decide_eq_true_eq] at fact
    rcases fact.2 with pos | neg
    · exact ⟨.pos, pos⟩
    · exact ⟨.neg, neg⟩

def initial := checked input oldWire (by apply ports; decide)
def dispatched := checked output newWire (by apply ports; decide)

private def cut : Cut 6 8 := ⟨0, 1, fun side => some (match side with
  | .first => .main 0 | .second => .aux 1 .second), fun side => some (.aux 6 side)⟩

private def keep (node : Fin 6) : Option (Fin 8) :=
  if node.val < 2 then none else some (node.castLE (by decide))

def dispatchStep : Step (fun _ => none) initial dispatched where
  cut := cut
  active := ⟨rfl, rfl⟩
  extra := none
  fresh := [0, 1, 6, 7]
  rule := .dispatch (chosen := .second)
    ⟨0, 1, 6, 7, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩ rfl rfl
  keep := keep
  removed := by decide
  unchanged := by decide
  injective := by decide
  distinct := by decide
  partition := by decide
  wiring := by
    have frame : ∀ src, (cut.image keep src).bind dispatched.peer =
        (initial.peer src).bind (cut.image keep) := by apply ports; decide
    intro src target mapped other
    have link := frame src
    rw [mapped, Option.bind_some] at link
    rw [link, Option.bind_eq_some_iff]
    constructor
    · rintro ⟨dst, wire, image⟩
      exact ⟨dst, .wire wire, image⟩
    · rintro ⟨dst, route, image⟩
      cases route with
      | wire connected => exact ⟨dst, connected, image⟩
      | across split => change Annihilate .case2 (.pair 2) at split; cases split

example : Receives dispatched (.aux 1 .first) (.pair 0 (.num 3) (.num 8)) :=
  ⟨.main 6, rfl, .pair (left := .main 2) (right := .main 3) rfl rfl (.num rfl) rfl (.num rfl)⟩

example : Direct.case2 (Heap.expose #[.num 3, .num 8, .pair 2 0 1]) 2 = some (.second, 0, 1) := rfl
example : Direct.case2 (Heap.expose #[.num 3, .num 8, .pair 1 0 1]) 2 = some (.first, 0, 1) := rfl
example : Direct.case2 (Heap.expose #[.pair 0 0 0]) 0 = none := rfl

end Binary

namespace Static

open Inference

example : summary (shared true) (.main 2) = some [] := by decide +kernel
example : stable (shared true) (.main 1) = true := by decide +kernel
example : summary (shared false) (.main 2) = none := by decide +kernel

private def fields : Net 1 := Binary.checked (fun _ => .pair 0) (fun _ => none) (by intro; rfl)

example : summary fields (.main 0) = some [.aux 0 .first, .aux 0 .second] := by decide +kernel

private def duplicated : Net 2 := Binary.checked
  (fun node => if node = 0 then .dup 42 else .pair 0)
  (fun port => match port with
    | .aux 0 side => some (.aux 1 side)
    | .aux 1 side => some (.aux 0 side)
    | _ => none) (by apply Binary.ports; decide)

example : summary duplicated (.main 1) = some [.main 0] := by decide +kernel

private def loop : Net 1 := Binary.checked (fun _ => .dup 0)
  (fun port => match port with
    | .main node => some (.aux node .first)
    | .aux node .first => some (.main node)
    | .aux _ .second => none) (by apply Binary.ports; decide)

example : summary loop (.aux 0 .second) = none := by decide +kernel

end Static

namespace Isolation

open Separation

private def owner (slot : Nat) : Side := if slot < 3 then .first else .second

private def row := Value.pair 0 (.num 3) (.num 8)

private def worker (net : Net 3) (offset : Nat) : Worker Value :=
  ⟨3, net, fun index => offset + index.val,
    fun {_ _} equal => Fin.ext (Nat.add_left_cancel equal), row, none⟩

private def jobs : World Value
  | .first => worker (shared true) 0
  | .second => worker (shared true) 3

private theorem isolated : Separated owner Value.expose jobs := by
  intro side
  cases side <;> exact ⟨by unfold Owned; decide, row, Value.represents row⟩

private def defs : Definitions := fun _ => none

private theorem readSum : Action defs owner Value.expose .first (jobs .first)
    {jobs .first with result := some 11} := .read _ sumFields 11 rfl

private theorem readProduct : Action defs owner Value.expose .second (jobs .second)
    {jobs .second with result := some 24} :=
  .read _ (.arithmetic .mul false (.field .first .number) (.field .second .number)) 24 rfl

theorem same_row : Separated owner Value.expose
    (put (put jobs .first {jobs .first with result := some 11})
      .second {jobs .second with result := some 24}) :=
  (diamond isolated readSum readProduct).2.2.2

theorem copy_and_read : Separated owner Value.expose
    (put (put jobs .first (worker copied 0)) .second {jobs .second with result := some 24}) := by
  have rewrite : Action defs owner Value.expose .first (jobs .first) (worker copied 0) :=
    .rewrite copyStep (by decide) (by decide) rfl rfl
  exact (diamond isolated rewrite readProduct).2.2.2

private def overlap : World Value
  | .first => jobs .first
    | .second => ⟨3, shared true, fun node => if node = 1 then 1 else 3 + node.val,
      by decide, row, none⟩

theorem shared_fan_rejected (owners : Nat → Side) :
    ¬Separated owners Value.expose overlap := by
  intro safe
  exact safe.disjoint (1 : Fin 3) (1 : Fin 3) rfl

example : (shared true).certify 5 (.main 2) = some (.pair 0 (.num 7) (.num 7), 0) := by
  simp [Net.certify, shared, wiring, source]

example : (shared true).certify 4 (.main 2) = none := by decide +kernel
example : (shared false).certify 5 (.main 2) = none := by decide +kernel

end Isolation

end Pine.Examples
