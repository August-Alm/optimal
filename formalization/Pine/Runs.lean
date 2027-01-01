import Pine.Recursive

namespace Pine.Runs

open Recursive

structure Key where
  start : Nat × Side
  repeated : Option (Nat × Side)
  finalField : Option (Nat × Side)
  deriving DecidableEq

def Key.route (key : Key) (count : Nat) : Recursive.Route :=
  key.start :: ((List.replicate count key.repeated.toList).flatten ++ key.finalField.toList)

abbrev Limits := Key → Nat

def insert (limits : Limits) (key : Key) (count : Nat) : Limits :=
  fun query => if query = key ∧ count = limits key + 1 then count else limits query

def Supported (seen : Recursive.Route → Prop) (limits : Limits) : Prop :=
  ∀ key count, 0 < count → count ≤ limits key → seen (key.route count)

theorem empty (seen : Recursive.Route → Prop) : Supported seen (fun _ => 0) := by
  intro key count positive within
  exact False.elim (Nat.not_lt_of_ge within positive)

theorem extend {seen : Recursive.Route → Prop} {limits : Limits} {key : Key} {count : Nat}
    (previous : Supported seen limits) (observed : seen (key.route count)) :
    Supported seen (insert limits key count) := by
  intro query length positive within
  unfold insert at within
  split at within
  · rename_i step
    obtain ⟨rfl, rfl⟩ := step
    rcases Nat.eq_or_lt_of_le within with equal | shorter
    · rw [equal]; exact observed
    · exact previous query length positive (Nat.le_of_lt_succ shorter)
  · exact previous query length positive within

theorem probe {State Site : Type} (machine : Machine State) (expose : Site → Option (Layer Site))
    {state : Option State} {site : Site} {limits : Limits} {key : Key} {count : Nat}
    (success : Accepts machine expose state site)
    (known : Known expose site (key.route count))
    (supported : Supported (fun route => needs machine state route) limits)
    (positive : 0 < count) (within : count ≤ limits key) :
    (probePath expose site ((key.route count).map Prod.snd)).isSome :=
  sound machine expose success known (supported key count positive within)

end Pine.Runs
