import Pine.Sharing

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

end Pine.Examples
