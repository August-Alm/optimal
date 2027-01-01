import Pine.Observation

namespace Pine

variable {Site : Type} (expose : Site → Option (Layer Site))

def probePath (site : Site) : List Side → Option (Layer Site)
  | [] => expose site
  | side :: rest => match expose site with
    | some (.pair _ left right) => probePath (if side = .first then left else right) rest
    | _ => none

def Query.before (query : Query) (site : Site) (path : List Side) : Option Word := do
  let _ ← probePath expose site path
  query.run expose site

theorem Query.before_iff (query : Query) (site : Site) (path : List Side) :
    query.before expose site path = query.run expose site ↔
      (query.run expose site).isSome → (probePath expose site path).isSome := by
  cases present : probePath expose site path <;> cases result : query.run expose site <;>
    simp [Query.before, present, result]

def Query.requiresPath : Query → List Side → Bool
  | _, [] => true
  | .number, _ :: _ => false
  | .field side body, next :: rest => decide (side = next) && body.requiresPath rest
  | .caseTag _ yes no, path@(_ :: _) => yes.requiresPath path && no.requiresPath path
  | .arithmetic _ _ left right, path@(_ :: _) => left.requiresPath path || right.requiresPath path

theorem Query.required (query : Query) (site : Site) (path : List Side)
    (needed : query.requiresPath path) (success : (query.run expose site).isSome) :
    (probePath expose site path).isSome := by
  induction query generalizing site path with
  | number =>
    cases path with
    | nil => cases found : expose site <;> simp_all [Query.run, probePath]
    | cons => simp [requiresPath] at needed
  | field side body ih =>
    cases found : expose site with
    | none => simp [Query.run, found] at success
    | some layer => cases layer with
      | num => simp [Query.run, found] at success
      | pair tag left right =>
        cases path with
        | nil => simp [probePath, found]
        | cons next rest =>
          simp [requiresPath] at needed
          obtain ⟨rfl, inner⟩ := needed
          simp only [Query.run, found] at success
          simp only [probePath, found]
          exact ih _ _ inner success
  | caseTag tag yes no ihYes ihNo =>
    cases found : expose site with
    | none => simp [Query.run, found] at success
    | some layer => cases layer with
      | num => simp [Query.run, found] at success
      | pair actual left right =>
        cases path with
        | nil => simp [probePath, found]
        | cons next rest =>
          simp [requiresPath] at needed
          simp only [Query.run, found] at success
          split at success
          · exact ihYes _ _ needed.1 success
          · exact ihNo _ _ needed.2 success
  | arithmetic op flip left right ihLeft ihRight =>
    cases lhs : left.run expose site <;> cases rhs : right.run expose site <;>
      simp [Query.run, lhs, rhs] at success
    cases path with
    | nil => exact ihLeft site [] (by cases left <;> rfl) (by simp [lhs])
    | cons next rest =>
      simp [requiresPath] at needed
      rcases needed with first | second
      · exact ihLeft _ _ first (by simp [lhs])
      · exact ihRight _ _ second (by simp [rhs])

theorem Query.advance (query : Query) (site : Site) (path : List Side)
    (needed : query.requiresPath path) :
    query.before expose site path = query.run expose site :=
  (query.before_iff expose site path).mpr (query.required expose site path needed)

private def partialPair : Nat → Option (Layer Nat)
  | 0 => some (.pair 1 1 2)
  | 2 => some (.num 42)
  | _ => none

example : (Query.field .second .number).run partialPair 0 = some 42 ∧
    (Query.field .second .number).before partialPair 0 [.first] = none := by decide

private def firstField := Query.field .first .number
private def secondField := Query.field .second .number

example : (Query.arithmetic .add false firstField secondField).requiresPath [.first] = true ∧
  (Query.arithmetic .add false firstField secondField).requiresPath [.second] = true := by decide

example : (Query.caseTag 1 secondField firstField).requiresPath [.second] = false ∧
  (Query.caseTag 1 secondField firstField).before partialPair 0 [.second] = some 42 ∧
  (Query.caseTag 1 secondField firstField).before partialPair 0 [.first] = none := by decide

end Pine
