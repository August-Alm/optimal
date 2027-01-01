import Pine.Paired

namespace Pine.Distribution

open Recursive

def prefixOf : Nat → Tree → Prop
  | 0, _ => True
  | depth + 1, .pair 2 _ tail => prefixOf depth tail
  | _, _ => False

def Wide (width : Nat) (rows : List Tree) := ∀ row ∈ rows, prefixOf width row

def split : List Tree → Option (Tree × List Tree)
  | [] => some (.pair 1 .missing .missing, [])
  | .pair 2 head tail :: rows => do
    let (column, rest) ← split rows
    return (.pair 2 head column, tail :: rest)
  | _ => none

theorem peel {rows : List Tree} {depth : Nat} (wide : Wide (depth + 1) rows) :
    ∃ column rest, split rows = some (column, rest) ∧ Wide depth rest := by
  induction rows with
  | nil => exact ⟨_, [], rfl, by simp [Wide]⟩
  | cons row rows ih =>
    have first := wide row (by simp)
    obtain ⟨column, rest, eq, smaller⟩ := ih (fun item member => wide item (by simp [member]))
    cases row with
    | pair tag head tail =>
      by_cases hit : tag = 2
      · subst tag
        refine ⟨.pair 2 head column, tail :: rest, by simp [split, eq], ?_⟩
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact first
        · exact smaller item member
      · simp [prefixOf, hit] at first
    | _ => simp [prefixOf] at first

variable (combine : Word → Word → Word → Word) (other : Tree)

def Uses : Nat → List Tree → Prop
  | 0, _ => True
  | _ + 1, [] => True
  | depth + 1, row :: rows =>
    row ≠ .missing ∧ match split (row :: rows) with
      | none => True
      | some (column, rest) =>
        (Paired.fold combine other column (some 0)).isSome ∧ Uses depth rest

def atDepth : Nat → Tree → Tree
  | 0, row => row
  | depth + 1, .pair 2 _ tail => atDepth depth tail
  | _, _ => .missing

theorem shape {depth : Nat} {row : Tree} {rows : List Tree}
    (wide : Wide depth (row :: rows)) (used : Uses combine other (depth + 1) (row :: rows)) :
    atDepth depth row ≠ .missing := by
  induction depth generalizing row rows with
  | zero => exact (show row ≠ .missing ∧ _ from used).1
  | succ depth ih =>
    have first := wide row (by simp)
    obtain ⟨column, rest, eq, smaller⟩ := peel (depth := depth) (rows := rows)
      (fun item member => wide item (by simp [member]))
    cases row with
    | pair tag head tail =>
      by_cases hit : tag = 2
      · subst tag
        rw [Uses, split, eq] at used
        apply ih (row := tail) (rows := rest) _ used.2.2
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact first
        · exact smaller item member
      · simp [prefixOf, hit] at first
    | _ => simp [prefixOf] at first

theorem payload {depth : Nat} {row : Tree} {rows : List Tree} {head more : Tree}
    (wide : Wide (depth + 1) (row :: rows))
    (used : Uses combine (.pair 2 head more) (depth + 1) (row :: rows)) :
    (Paired.payload depth row).isSome := by
  induction depth generalizing row rows with
  | zero =>
    have first := wide row (by simp)
    obtain ⟨column, rest, eq, _⟩ := peel (depth := 0) (rows := rows)
      (fun item member => wide item (by simp [member]))
    cases row with
    | pair tag value tail =>
      by_cases hit : tag = 2
      · subst tag
        rw [Uses, split, eq] at used
        exact (Paired.required combine (left := .pair 2 head more)
          (right := .pair 2 value column) (acc := some 0) .here used.2.1).2
      · simp [prefixOf, hit] at first
    | _ => simp [prefixOf] at first
  | succ depth ih =>
    have first := wide row (by simp)
    obtain ⟨column, rest, eq, smaller⟩ := peel (depth := depth + 1) (rows := rows)
      (fun item member => wide item (by simp [member]))
    cases row with
    | pair tag value tail =>
      by_cases hit : tag = 2
      · subst tag
        rw [Uses, split, eq] at used
        apply ih (row := tail) (rows := rest) _ used.2.2
        intro item member
        rcases List.mem_cons.mp member with rfl | member
        · exact first
        · exact smaller item member
      · simp [prefixOf, hit] at first
    | _ => simp [prefixOf] at first

example : Uses combine other 1 [.pair 2 .missing .missing, .pair 1 .missing .missing] :=
  ⟨(by intro impossible; cases impossible), True.intro⟩

example : Uses combine (.pair 1 .missing .missing) 1 [.pair 2 .missing .missing] :=
  ⟨(by intro impossible; cases impossible), ⟨rfl, True.intro⟩⟩

end Pine.Distribution
