import Pine.Recursive

namespace Pine.Recursive.Examples

inductive Walk where
  | shape
  | contents
  | transform
  | branches

def program (walk : Walk) (tag : Nat) : Clause Walk :=
  if tag != 2 then ⟨tag, fun _ => .ignore⟩ else
  match walk with
  | .shape => ⟨tag, fun side => if side = .first then .ignore else .strict .shape⟩
  | .contents => ⟨tag, fun side => if side = .first then .inspect else .strict .contents⟩
  | .transform => ⟨tag, fun side => if side = .first then .copy else .map .transform⟩
  | .branches => ⟨tag, fun _ => .strict .branches⟩

def walkNeeds (walk : Walk) (route : Route) : Bool :=
  needs (infer inspect (compile program)) (some (.call walk none)) route

def transformNeeds (consumer : Walk) (route : Route) : Bool :=
  let output := infer inspect (compile program)
  needs (infer output (compile program)) (some (.call .transform (some (.call consumer none)))) route

example : walkNeeds .shape [(2, .second), (2, .second)] = true := by decide
example : walkNeeds .shape [(2, .second), (2, .first)] = false := by decide
example : walkNeeds .contents [(2, .second), (2, .first)] = true := by decide
example : walkNeeds .contents [(2, .second), (1, .first)] = false := by decide
example : walkNeeds .transform [(2, .second)] = false := by decide
example : transformNeeds .shape [(2, .second), (2, .second)] = true := by decide
example : transformNeeds .shape [(2, .second), (2, .first)] = false := by decide
example : transformNeeds .contents [(2, .second), (2, .first)] = true := by decide
example : walkNeeds .branches [(2, .first), (2, .second), (2, .first)] = true := by decide

example : Evaluates program (.map .shape) (.pair 2 .missing (.pair 1 .missing .missing))
    (.pair 2 .missing .missing) := by
  apply Evaluates.call
  · exact .ignore
  · exact .force (.call .ignore .ignore) rfl

end Pine.Recursive.Examples
