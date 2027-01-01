import Pine.Prefix

namespace Pine.Schedule

abbrev Cache (Site : Type) := Site → Option (Layer Site)

inductive Code (Site : Type) where
  | done (value : Layer Site)
  | ask (site : Site) (resume : Layer Site → Code Site)

variable {Site : Type} {cache full : Cache Site} {site : Site} {value : Layer Site}

def Extends (small large : Cache Site) :=
  ∀ ⦃key layer⦄, small key = some layer → large key = some layer

def Code.run (read : Cache Site) : Code Site → Sum Site (Layer Site)
  | .done result => .inr result
  | .ask key resume => match read key with
    | none => .inl key
    | some layer => (resume layer).run read

theorem Code.stable (code : Code Site) (extendsCache : Extends cache full)
    (ready : code.run cache = .inr value) : code.run full = .inr value := by
  induction code with
  | done => exact ready
  | ask key resume ih =>
    cases found : cache key with
    | none => simp [run, found] at ready
    | some layer =>
      simp only [run, found] at ready
      simp only [run, extendsCache found]
      exact ih layer ready

theorem Code.missing (code : Code Site) {prior : Cache Site}
  (extendsCache : Extends cache full) (extendsPrior : Extends prior full)
  (blocked : code.run cache = .inl site) (ready : code.run prior = .inr value) :
  cache site = none ∧ ∃ layer, prior site = some layer := by
  induction code with
  | done => contradiction
  | ask key resume ih =>
    cases found : cache key with
    | none =>
      simp only [run, found, Sum.inl.injEq] at blocked
      subst key
      refine ⟨found, ?_⟩
      cases hit : prior site with
      | none => simp [run, hit] at ready
      | some layer => exact ⟨layer, rfl⟩
    | some layer =>
      simp only [run, found] at blocked
      cases hit : prior key with
      | none => simp [run, hit] at ready
      | some old =>
        have eq := Option.some.inj ((extendsPrior hit).symm.trans (extendsCache found))
        subst old
        simp only [run, hit] at ready
        exact ih layer blocked ready

abbrev Program (Site : Type) := Site → Code Site

variable [DecidableEq Site] {program : Program Site}

def save (read : Cache Site) (key : Site) (layer : Layer Site) : Cache Site :=
  fun other => if other = key then some layer else read other

inductive Built (program : Program Site) : Cache Site → List Site → Prop where
  | empty : Built program (fun _ => none) []
  | add {read keys key layer} : Built program read keys → read key = none →
      (program key).run read = .inr layer → Built program (save read key layer) (key :: keys)

inductive Force (program : Program Site) (read : Cache Site) : Site → Site → Layer Site → Prop where
  | finish {key layer} : read key = none → (program key).run read = .inr layer →
      Force program read key key layer
  | follow {key dep target layer} : read key = none → (program key).run read = .inl dep →
      Force program read dep target layer → Force program read key target layer

variable {keys : List Site} {prior : Cache Site} {target : Site}

theorem Built.available (built : Built program prior keys) (included : Extends prior full)
    (hit : prior site = some value) : site ∈ keys ∧ (program site).run full = .inr value := by
  induction built with
  | empty => contradiction
  | @add read rest key layer _ absent ready ih =>
    have smaller : Extends read full := by
      intro other result found
      apply included
      by_cases eq : other = key
      · subst other; rw [absent] at found; contradiction
      · simp [save, eq, found]
    by_cases eq : site = key
    · subst site
      simp [save] at hit
      subst value
      exact ⟨by simp, Code.stable _ smaller ready⟩
    · simp [save, eq] at hit
      obtain ⟨member, result⟩ := ih smaller hit
      exact ⟨List.mem_cons_of_mem _ member, result⟩

theorem Built.progress (built : Built program prior keys) (included : Extends prior full)
    (consistent : Extends cache full) (hit : prior site = some value) (absent : cache site = none) :
    ∃ key layer, Force program cache site key layer := by
  induction built generalizing site value with
  | empty => contradiction
  | @add read rest key layer _ fresh ready ih =>
    have smaller : Extends read full := by
      intro other result found
      apply included
      by_cases eq : other = key
      · subst other; rw [fresh] at found; contradiction
      · simp [save, eq, found]
    by_cases eq : site = key
    · subst site
      cases attempt : (program key).run cache with
      | inr result => exact ⟨key, result, .finish absent attempt⟩
      | inl dep =>
        obtain ⟨missing, old, earlier⟩ := Code.missing _ consistent smaller attempt ready
        obtain ⟨next, result, work⟩ := ih smaller earlier missing
        exact ⟨next, result, .follow absent attempt work⟩
    · simp [save, eq] at hit
      exact ih smaller hit absent

theorem Force.sound (work : Force program cache site target value)
    (built : Built program full keys) (consistent : Extends cache full)
    (present : ∃ layer, full site = some layer) :
    cache target = none ∧ full target = some value ∧ target ∈ keys := by
  induction work with
  | finish absent ready =>
    obtain ⟨layer, hit⟩ := present
    obtain ⟨member, result⟩ := built.available (fun _ _ found => found) hit
    have eq := Sum.inr.inj (result.symm.trans (Code.stable _ consistent ready))
    subst layer
    exact ⟨absent, hit, member⟩
  | follow _ blocked _ ih =>
    obtain ⟨layer, hit⟩ := present
    have ready := (built.available (fun _ _ found => found) hit).2
    exact ih (Code.missing _ consistent (fun _ _ found => found) blocked ready).2

inductive Request (read : Cache Site) : Query → Site → Site → Prop where
  | path {query root route key} : query.requiresPath route → endpoint read root route = some key →
      Request read query root key
  | field {query root key side tag left right} : read root = some (.pair tag left right) →
      Request read query (if side = .first then left else right) key →
      Request read (.field side query) root key
  | branch {root key tag actual left right yes no} : read root = some (.pair actual left right) →
      Request read (if actual = tag then yes else no) root key →
      Request read (.caseTag tag yes no) root key
  | left {root key op flip lhs rhs} : Request read lhs root key →
      Request read (.arithmetic op flip lhs rhs) root key
  | right {root key op flip lhs rhs} : Request read rhs root key →
      Request read (.arithmetic op flip lhs rhs) root key

variable {query : Query} {root : Site} {answer : Word}

omit [DecidableEq Site] in
private theorem reached {route : List Side} (consistent : Extends cache full)
    (found : endpoint cache root route = some site) (known : (probePath full root route).isSome) :
    ∃ layer, full site = some layer := by
  induction route generalizing root with
  | nil =>
    simp [endpoint] at found
    subst root
    exact Option.isSome_iff_exists.mp known
  | cons side rest ih =>
    cases hit : cache root with
    | none => simp [endpoint, hit] at found
    | some layer => cases layer with
      | num => simp [endpoint, hit] at found
      | pair tag left right =>
        simp only [endpoint, hit] at found
        simp only [probePath, consistent hit] at known
        exact ih found known

omit [DecidableEq Site] in
theorem Request.present (request : Request cache query root site) (consistent : Extends cache full)
    (success : (query.run full root).isSome) : ∃ layer, full site = some layer := by
  induction request with
  | path needed found => exact reached consistent found (Query.required full _ _ _ needed success)
  | field hit _ ih =>
    simp only [Query.run, consistent hit] at success
    exact ih success
  | branch hit _ ih =>
    simp only [Query.run, consistent hit] at success
    apply ih
    split <;> split at success <;> simp_all
  | @left root _ _ _ lhs rhs _ ih | @right root _ _ _ lhs rhs _ ih =>
    apply ih
    cases first : lhs.run full root <;> cases second : rhs.run full root <;>
      simp [Query.run, first, second] at success ⊢

omit [DecidableEq Site] in
theorem ready_or_request (consistent : Extends cache full) (success : query.run full root = some answer) :
    query.run cache root = some answer ∨ ∃ key, Request cache query root key ∧ cache key = none := by
  induction query generalizing root answer with
  | number =>
    cases hit : cache root with
    | none => exact .inr ⟨root, .path (route := []) rfl rfl, hit⟩
    | some layer => simp only [Query.run, consistent hit] at success; left; simpa [Query.run, hit] using success
  | field side body ih =>
    cases hit : cache root with
    | none => exact .inr ⟨root, .path (route := []) rfl rfl, hit⟩
    | some layer => cases layer with
      | num => simp [Query.run, consistent hit] at success
      | pair tag left right =>
        simp only [Query.run, consistent hit] at success
        rcases ih success with result | ⟨key, request, absent⟩
        · exact .inl (by simpa [Query.run, hit] using result)
        · exact .inr ⟨key, .field hit request, absent⟩
  | caseTag tag yes no ihYes ihNo =>
    cases hit : cache root with
    | none => exact .inr ⟨root, .path (route := []) rfl rfl, hit⟩
    | some layer => cases layer with
      | num => simp [Query.run, consistent hit] at success
      | pair actual left right =>
        by_cases eq : actual = tag
        · simp [Query.run, consistent hit, eq] at success
          rcases ihYes success with result | ⟨key, request, absent⟩
          · exact .inl (by simpa [Query.run, hit, eq] using result)
          · exact .inr ⟨key, .branch hit (by simpa [eq] using request), absent⟩
        · simp [Query.run, consistent hit, eq] at success
          rcases ihNo success with result | ⟨key, request, absent⟩
          · exact .inl (by simpa [Query.run, hit, eq] using result)
          · exact .inr ⟨key, .branch hit (by simpa [eq] using request), absent⟩
  | arithmetic op flip lhs rhs ihLeft ihRight =>
    cases first : lhs.run full root <;> cases second : rhs.run full root <;>
      simp [Query.run, first, second] at success
    rcases ihLeft first with ready | ⟨key, request, absent⟩
    · rcases ihRight second with other | ⟨key, request, absent⟩
      · exact .inl (by simp [Query.run, ready, other, success])
      · exact .inr ⟨key, .right request, absent⟩
    · exact .inr ⟨key, .left request, absent⟩

omit [DecidableEq Site] in
theorem result_stable (consistent : Extends cache full) (ready : query.run cache root = some answer) :
    query.run full root = some answer := by
  induction query generalizing root answer with
  | number =>
    cases hit : cache root with
    | none => simp [Query.run, hit] at ready
    | some layer => simpa [Query.run, hit, consistent hit] using ready
  | field side body ih =>
    cases hit : cache root with
    | none => simp [Query.run, hit] at ready
    | some layer => cases layer with
      | num => simp [Query.run, hit] at ready
      | pair => simp only [Query.run, hit, consistent hit] at ready ⊢; exact ih ready
  | caseTag tag yes no ihYes ihNo =>
    cases hit : cache root with
    | none => simp [Query.run, hit] at ready
    | some layer => cases layer with
      | num => simp [Query.run, hit] at ready
      | pair actual =>
        by_cases eq : tag = actual
        · simp [Query.run, hit, consistent hit, eq] at ready ⊢; exact ihYes ready
        · simp [Query.run, hit, consistent hit, Ne.symm eq] at ready ⊢; exact ihNo ready
  | arithmetic op flip lhs rhs ihLeft ihRight =>
    cases first : lhs.run cache root <;> cases second : rhs.run cache root <;>
      simp [Query.run, first, second] at ready
    simp [Query.run, ihLeft first, ihRight second, ready]

def debt (read : Cache Site) : List Site → Nat
  | [] => 0
  | key :: rest => debt read rest + if (read key).isSome then 0 else 1

private theorem decrease (absent : cache site = none) (layer : Layer Site) (list : List Site) :
    debt (save cache site layer) list ≤ debt cache list ∧
    (site ∈ list → debt (save cache site layer) list < debt cache list) := by
  induction list with
  | nil => simp [debt]
  | cons key rest ih =>
    simp only [debt, List.mem_cons]
    by_cases eq : key = site
    · subst key
      simp [save, absent] at ih ⊢
      omega
    · have same : save cache site layer key = cache key := by simp [save, eq]
      simp only [same, Ne.symm eq, false_or]
      constructor
      · exact Nat.add_le_add_right ih.1 _
      · intro member; exact Nat.add_lt_add_right (ih.2 member) _

inductive Step (program : Program Site) (query : Query) (root : Site) : Cache Site → Cache Site → Prop where
  | publish {read key dest layer} : query.run read root = none → Request read query root key →
      Force program read key dest layer → Step program query root read (save read dest layer)

inductive Completes (program : Program Site) (query : Query) (root : Site) (answer : Word) :
    Cache Site → Prop where
  | stop {read} : query.run read root = some answer → Completes program query root answer read
  | more {read} : (∃ next, Step program query root read next) →
      (∀ next, Step program query root read next → Completes program query root answer next) →
      Completes program query root answer read

theorem reordering (built : Built program full keys) (success : query.run full root = some answer)
    (consistent : Extends cache full) : Completes program query root answer cache := by
  suffices bounded : ∀ budget : Nat, ∀ read, Extends read full → debt read keys ≤ budget →
      Completes program query root answer read from bounded _ cache consistent (Nat.le_refl _)
  intro budget
  induction budget using Nat.strongRecOn with
  | ind budget ih =>
    intro read compatible bound
    cases result : query.run read root with
    | some actual =>
      have eq := Option.some.inj ((result_stable compatible result).symm.trans success)
      exact .stop (eq ▸ result)
    | none =>
      have ok : (query.run full root).isSome := by simp [success]
      apply Completes.more
      · rcases ready_or_request compatible success with ready | ⟨key, request, missing⟩
        · rw [result] at ready; contradiction
        obtain ⟨layer, hit⟩ := request.present compatible ok
        obtain ⟨dest, value, work⟩ := built.progress (fun _ _ found => found) compatible hit missing
        exact ⟨_, .publish result request work⟩
      · intro next step
        cases step with
        | @publish key dest layer _ request work =>
          obtain ⟨missing, agrees, member⟩ := work.sound built compatible (request.present compatible ok)
          have less := Nat.lt_of_lt_of_le ((decrease missing layer keys).2 member) bound
          refine ih _ less _ ?_ (Nat.le_refl _)
          intro other output found
          by_cases eq : other = dest
          · subst other; rw [agrees]; simpa [save] using found
          · exact compatible (by simpa [save, eq] using found)

theorem from_empty (built : Built program full keys) (success : query.run full root = some answer) :
    Completes program query root answer (fun _ => none) :=
  reordering built success (by intro key layer hit; contradiction)

private theorem Step.blocked (step : Step program query root cache prior) :
    query.run cache root = none := by
  cases step with
  | publish blocked => exact blocked

structure Machine (State Site : Type) where
  read : State → Cache Site
  result : State → Option Word
  move : State → State → Prop
  remaining : State → Nat

variable {State : Type} {machine : Machine State Site} {state : State}

structure Refines (machine : Machine State Site) (program : Program Site) (query : Query)
    (root : Site) (valid : State → Prop) : Prop where
  result : ∀ current word, valid current → machine.result current = some word →
    query.run (machine.read current) root = some word
  progress : ∀ current, valid current → machine.result current = none →
    ((query.run (machine.read current) root).isSome ∨
      ∃ next, Step program query root (machine.read current) next) →
    ∃ next, machine.move current next
  simulate : ∀ current next, valid current → machine.result current = none → machine.move current next →
    valid next ∧ (Step program query root (machine.read current) (machine.read next) ∨
      (machine.read next = machine.read current ∧ machine.remaining next < machine.remaining current))

inductive Returns (machine : Machine State Site) (answer : Word) : State → Prop where
  | stop {current} : machine.result current = some answer → Returns machine answer current
  | more {current} : machine.result current = none → (∃ next, machine.move current next) →
      (∀ next, machine.move current next → Returns machine answer next) → Returns machine answer current

theorem Refines.termination {valid : State → Prop}
    (model : Refines machine program query root valid)
    (built : Built program full keys) (success : query.run full root = some answer)
    (initial : valid state) (empty : machine.read state = fun _ => none) :
    Returns machine answer state := by
  have lift : ∀ read, Completes program query root answer read →
      ∀ current, valid current → machine.read current = read → Returns machine answer current := by
    intro read complete
    induction complete with
    | @stop read done =>
      intro current live view
      induction current using (measure machine.remaining).wf.induction with
      | h current ih =>
        cases finished : machine.result current with
        | some word =>
          have result := model.result current word live finished
          rw [view, done] at result
          exact .stop (Option.some.inj result ▸ finished)
        | none =>
          refine .more finished (model.progress current live finished (.inl (by simp [view, done]))) ?_
          intro next move
          obtain ⟨safe, action | ⟨same, less⟩⟩ := model.simulate current next live finished move
          · rw [view] at action
            exact absurd (action.blocked.symm.trans done) (by simp)
          · exact ih next less safe (same.trans view)
    | @more read progress _ advance =>
      intro current live view
      induction current using (measure machine.remaining).wf.induction with
      | h current ih =>
        cases finished : machine.result current with
        | some word =>
          have result := model.result current word live finished
          rw [view] at result
          obtain ⟨_, step⟩ := progress
          exact absurd (step.blocked.symm.trans result) (by simp)
        | none =>
          refine .more finished (model.progress current live finished (.inr (view.symm ▸ progress))) ?_
          intro next move
          obtain ⟨safe, action | ⟨same, less⟩⟩ := model.simulate current next live finished move
          · rw [view] at action
            exact advance _ action next safe rfl
          · exact ih next less safe (same.trans view)
  exact lift _ (from_empty built success) state initial empty

end Pine.Schedule
