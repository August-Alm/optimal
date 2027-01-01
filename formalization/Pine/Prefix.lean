import Pine.Demand

namespace Pine

variable {Site : Type} (expose : Site → Option (Layer Site))

def Query.visits : Query → Site → List Site
  | .number, site => [site]
  | .field side body, site => site :: match expose site with
    | some (.pair _ left right) => body.visits (if side = .first then left else right)
    | _ => []
  | .caseTag tag yes no, site => site :: match expose site with
    | some (.pair actual _ _) => if tag = actual then yes.visits site else no.visits site
    | _ => []
  | .arithmetic _ _ left right, site =>
    left.visits site ++ if (left.run expose site).isSome then right.visits site else []

def endpoint (site : Site) : List Side → Option Site
  | [] => some site
  | side :: rest => match expose site with
    | some (.pair _ left right) => endpoint (if side = .first then left else right) rest
    | _ => none

theorem Query.visits_required (query : Query) (site : Site) (path : List Side)
    (needed : query.requiresPath path) (success : (query.run expose site).isSome) :
    ∃ target, endpoint expose site path = some target ∧ target ∈ query.visits expose site := by
  induction query generalizing site path with
  | number =>
    cases path with
    | nil => exact ⟨site, rfl, by simp [visits]⟩
    | cons => simp [requiresPath] at needed
  | field side body ih =>
    cases path with
    | nil => exact ⟨site, rfl, by simp [visits]⟩
    | cons branch rest =>
      simp [requiresPath] at needed
      obtain ⟨rfl, inner⟩ := needed
      cases found : expose site with
      | none => simp [run, found] at success
      | some layer => cases layer with
        | num => simp [run, found] at success
        | pair tag left right =>
          simp only [run, found] at success
          obtain ⟨target, route, seen⟩ := ih _ rest inner success
          exact ⟨target, by simpa [endpoint, found] using route, by simp [visits, found, seen]⟩
  | caseTag tag yes no ihYes ihNo =>
    cases path with
    | nil => exact ⟨site, rfl, by simp [visits]⟩
    | cons branch rest =>
      simp only [requiresPath, Bool.and_eq_true] at needed
      cases found : expose site with
      | none => simp [run, found] at success
      | some layer => cases layer with
        | num => simp [run, found] at success
        | pair actual left right =>
          by_cases eq : tag = actual
          · simp [run, found, eq] at success
            obtain ⟨target, route, seen⟩ := ihYes site _ needed.1 success
            exact ⟨target, route, by simp [visits, found, eq, seen]⟩
          · simp [run, found, Ne.symm eq] at success
            obtain ⟨target, route, seen⟩ := ihNo site _ needed.2 success
            exact ⟨target, route, by simp [visits, found, eq, seen]⟩
  | arithmetic op flip left right ihLeft ihRight =>
    cases lhs : left.run expose site <;> cases rhs : right.run expose site <;>
      simp [run, lhs, rhs] at success
    have either : left.requiresPath path ∨ right.requiresPath path := by
      cases path with
      | nil => left; cases left <;> rfl
      | cons => simpa [requiresPath] using needed
    rcases either with first | second
    · obtain ⟨target, route, seen⟩ := ihLeft site path first (by simp [lhs])
      exact ⟨target, route, by simp [visits, seen]⟩
    · obtain ⟨target, route, seen⟩ := ihRight site path second (by simp [rhs])
      exact ⟨target, route, by simp [visits, lhs, seen]⟩

namespace Prefix

inductive Location where
  | root | guard | tail
  deriving DecidableEq

def input (head : Option Word) : Location → Option (Layer Location)
  | .root => some (.pair 0 .guard .tail)
  | .guard => head.map Layer.num
  | .tail => some (.num 101)

def total : Query := .arithmetic .add false (.field .first .number) (.field .second .number)

theorem same_result (head : Option Word) :
    total.before (input head) .root [.second] = total.run (input head) .root :=
  total.advance (input head) .root [.second] (by decide)

theorem not_visited : total.requiresPath [.second] ∧
    probePath (input none) .root [.second] = some (.num 101) ∧
    Location.tail ∉ total.visits (input none) .root := by
  exact ⟨rfl, rfl, by decide⟩

theorem not_prefix (head : Word) :
    (total.run (input (some head)) .root).isSome ∧
    ¬ [Location.root, .tail] <+: total.visits (input (some head)) .root := by
  constructor
  · simp [total, Query.run, input]
  · intro initial
    obtain ⟨suffix, eq⟩ := initial
    simp [total, Query.visits, input] at eq

theorem no_unconditional_advancement :
    ¬ (∀ (query : Query) (read : Location → Option (Layer Location)) (site : Location)
    (path : List Side), query.requiresPath path →
    ∃ target, endpoint read site path = some target ∧ target ∈ query.visits read site) := by
  intro always
  obtain ⟨target, route, seen⟩ := always total (input none) .root [.second] not_visited.1
  have eq : Location.tail = target := Option.some.inj route
  exact not_visited.2.2 (eq.symm ▸ seen)

end Prefix
end Pine
