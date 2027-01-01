import Pine.Schedule

namespace Pine.Schedule

variable {Site : Type} [DecidableEq Site] {program : Program Site} {query : Query} {root : Site}
  {read prior full : Cache Site} {keys : List Site} {site dep : Site} {value : Layer Site}

private theorem earlier (built : Built program prior keys) (included : Extends prior full)
    (consistent : Extends read full) (hit : prior site = some value)
    (blocked : (program site).run read = .inl dep) :
    keys.idxOf site < keys.idxOf dep ∧ keys.idxOf dep < keys.length := by
  induction built with
  | empty => contradiction
  | @add before rest key layer history fresh ready ih =>
    have smaller : Extends before full := by
      intro other result found
      apply included
      by_cases eq : other = key
      · subst other; rw [fresh] at found; contradiction
      · simp [save, eq, found]
    by_cases eq : key = site
    · subst key
      obtain ⟨_, old, earlierRead⟩ := Code.missing _ consistent smaller blocked ready
      have different : site ≠ dep := by intro same; subst dep; rw [fresh] at earlierRead; contradiction
      have member := (history.available smaller earlierRead).1
      simp [List.idxOf_cons, different, List.idxOf_lt_length_of_mem member]
    · simp [save, Ne.symm eq] at hit
      obtain ⟨less, bound⟩ := ih smaller hit
      have different : key ≠ dep := by
        intro same
        subst key
        have readySite := (history.available (fun _ _ found => found) hit).2
        obtain ⟨_, _, earlierRead⟩ := Code.missing _ consistent smaller blocked readySite
        rw [fresh] at earlierRead
        contradiction
      simp [List.idxOf_cons, eq, different, less, bound]

abbrev Cursor (Site : Type) := Cache Site × Option Site

inductive Move (program : Program Site) (query : Query) (root : Site) : Cursor Site → Cursor Site → Prop where
  | start {cache key} : query.run cache root = none → Request cache query root key → cache key = none →
      Move program query root (cache, none) (cache, some key)
  | chase {cache key next} : (program key).run cache = .inl next →
      Move program query root (cache, some key) (cache, some next)
  | store {cache key layer} : (program key).run cache = .inr layer →
      Move program query root (cache, some key) (save cache key layer, none)

def evaluator (program : Program Site) (query : Query) (root : Site) (keys : List Site) :
    Machine (Cursor Site) Site where
  read := Prod.fst
  result state := query.run state.1 root
  move := Move program query root
  remaining state := match state.2 with
    | none => keys.length + 1
    | some key => keys.length - keys.idxOf key

def Valid (program : Program Site) (query : Query) (root : Site) (full : Cache Site)
    (state : Cursor Site) : Prop :=
  Extends state.1 full ∧ ∀ key, state.2 = some key →
    state.1 key = none ∧ (∃ layer, full key = some layer) ∧
    ∀ dest layer, Force program state.1 key dest layer →
      ∃ requested, Request state.1 query root requested ∧ Force program state.1 requested dest layer

variable {answer : Word}

theorem evaluator_refines (built : Built program full keys) (success : query.run full root = some answer) :
    Refines (evaluator program query root keys) program query root (Valid program query root full) := by
  have ok : (query.run full root).isSome := by simp [success]
  constructor
  · exact fun _ _ _ result => result
  · rintro ⟨cache, cursor⟩ valid blocked _
    change query.run cache root = none at blocked
    change ∃ next, Move program query root (cache, cursor) next
    cases cursor with
    | none =>
      rcases ready_or_request valid.1 success with done | ⟨key, request, missing⟩
      · change query.run cache root = some answer at done
        rw [blocked] at done; contradiction
      exact ⟨_, .start blocked request missing⟩
    | some key =>
      cases result : (program key).run cache with
      | inl next => exact ⟨_, .chase result⟩
      | inr layer => exact ⟨_, .store result⟩
  · intro current next valid pending move
    change Move program query root current next at move
    cases move with
    | @start cache key _ request missing =>
      refine ⟨⟨valid.1, ?_⟩, .inr ⟨rfl, ?_⟩⟩
      · intro other equal
        cases Option.some.inj equal
        exact ⟨missing, request.present valid.1 ok, fun _ _ work => ⟨key, request, work⟩⟩
      · simp only [evaluator]; omega
    | @chase cache key next blocked =>
      obtain ⟨missing, ⟨layer, hit⟩, resume⟩ := valid.2 key rfl
      have ready := (built.available (fun _ _ found => found) hit).2
      obtain ⟨absent, present⟩ := Code.missing _ valid.1 (fun _ _ found => found) blocked ready
      obtain ⟨less, bound⟩ := earlier built (fun _ _ found => found) valid.1 hit blocked
      refine ⟨⟨valid.1, ?_⟩, .inr ⟨rfl, ?_⟩⟩
      · intro other equal
        cases Option.some.inj equal
        exact ⟨absent, present, fun dest result work => resume dest result (.follow missing blocked work)⟩
      · simp only [evaluator]; omega
    | @store cache key layer result =>
      obtain ⟨missing, _, resume⟩ := valid.2 key rfl
      obtain ⟨requested, request, work⟩ := resume key layer (.finish missing result)
      have hit := (work.sound built valid.1 (request.present valid.1 ok)).2.1
      refine ⟨⟨?_, by simp⟩, .inl (.publish pending request work)⟩
      intro other output found
      change save cache key layer other = some output at found
      by_cases eq : other = key
      · subst other; rw [hit]; simpa [save] using found
      · exact valid.1 (by simpa [save, eq] using found)

theorem chase_terminates (built : Built program full keys) (success : query.run full root = some answer) :
    Returns (evaluator program query root keys) answer (fun _ => none, none) := by
  apply (evaluator_refines built success).termination built success _ rfl
  exact ⟨by intro key layer hit; contradiction, by simp⟩

end Pine.Schedule
