import Pine.Recursive

namespace Pine.Paired

open Recursive

def number : Tree → Option Word
  | .num word => some word
  | _ => none

variable (combine : Word → Word → Word → Word)

def update (acc : Option Word) (left right : Tree) : Option Word := do
  let current ← acc
  let first ← number left
  let second ← number right
  return combine current first second

def fold : Tree → Tree → Option Word → Option Word
  | .pair 1 _ _, _, acc => acc
  | .pair 2 _ _, .pair 1 _ _, acc => acc
  | .pair 2 left more, .pair 2 right rest, acc =>
      fold more rest (update combine acc left right)
  | _, _, _ => none

theorem strict (left right : Tree) (acc : Option Word)
    (success : (fold combine left right acc).isSome) : acc.isSome := by
  induction left, right, acc using fold.induct combine with
  | case1 | case2 => exact success
  | case3 _ _ _ _ current ih =>
    have needed := ih success
    cases current with
    | none => simp [update] at needed
    | some => rfl
  | case4 => rw [fold] at success <;> first | assumption | contradiction

inductive Aligned : Nat → Tree → Tree → Prop where
  | here {left more right rest} : Aligned 0 (.pair 2 left more) (.pair 2 right rest)
  | next {depth left more right rest} : Aligned depth more rest →
      Aligned (depth + 1) (.pair 2 left more) (.pair 2 right rest)

def payload : Nat → Tree → Option Word
  | 0, .pair 2 value _ => number value
  | depth + 1, .pair 2 _ tail => payload depth tail
  | _, _ => none

theorem required {depth : Nat} {left right : Tree} {acc : Option Word}
    (known : Aligned depth left right) (success : (fold combine left right acc).isSome) :
    (payload depth left).isSome ∧ (payload depth right).isSome := by
  induction known generalizing acc with
  | @here first more second rest =>
    rw [fold] at success
    have used := strict combine more rest _ success
    cases acc <;> cases hfirst : number first <;> cases hsecond : number second <;>
      simp [payload, update, hfirst, hsecond] at used ⊢
  | next _ ih =>
    rw [fold] at success
    exact ih success

example : fold combine (.pair 1 .missing .missing) .missing (some 0) = some 0 := rfl
example : fold combine (.pair 2 .missing .missing) (.pair 1 .missing .missing) (some 0) = some 0 := rfl

end Pine.Paired
