import Pine.Connection

namespace Pine.Inference

variable {size total : Nat} {net : Net size} {whole : Net total}
    {inputs : Facts size} {port : Port size} {deps : List (Port size)}

/-- `none` is blocked; `some []` needs no assumptions. -/
abbrev Summary (size : Nat) := Option (List (Port size))

def holds (inputs : Facts size) : Summary size → Bool
  | none => false
  | some required => required.all inputs

def combine : Summary size → Summary size → Summary size
  | some left, some right => some (left ++ right).eraseDups
  | _, _ => none

theorem holds_combine (left right : Summary size) :
    holds inputs (combine left right) = (holds inputs left && holds inputs right) := by
  cases left <;> cases right <;> simp [holds, combine]
  apply Bool.eq_iff_iff.mpr
  simp [List.all_eq_true, List.mem_eraseDups, or_imp, forall_and]

def need (net : Net size) (previous : Port size → Summary size) (dst : Port size) : Summary size :=
  match net.peer dst with
  | none => some [dst]
  | some src => previous src

def symbolic (net : Net size) : Nat → Port size → Summary size
  | 0 => fun _ => none
  | count + 1 =>
    let field := need net (symbolic net count)
    fun port => match port with
    | .main node => match net.agent node with
      | .num _ => some []
      | .pair _ => combine (field (.aux node .first)) (field (.aux node .second))
      | _ => none
    | .aux node _ => match net.agent node with
      | .dup _ => field (.main node)
      | _ => none

def summary (net : Net size) := symbolic net (ports size).length

theorem exact_summary (net : Net size) (inputs : Facts size) (port : Port size) :
    holds inputs (summary net port) = solve net inputs port := by
  unfold summary solve
  generalize (ports size).length = count
  induction count generalizing port with
  | zero => rfl
  | succ count ih =>
    have field (dst : Port size) : holds inputs (need net (symbolic net count) dst) =
        read net inputs (rounds net inputs count) dst := by
      unfold need read
      cases net.peer dst with
      | none => simp [holds]
      | some src => exact ih src
    cases port with
    | main node | aux node _ =>
      cases agent : net.agent node <;>
        simp only [symbolic, rounds, transfer, agent, holds_combine, field] <;> rfl

theorem requirements (report : summary net port = some deps) (inputs : Facts size) :
    solve net inputs port = true ↔ ∀ dst ∈ deps, inputs dst = true := by
  rw [← exact_summary, report, holds, List.all_eq_true]

theorem blocked (report : summary net port = none) (inputs : Facts size) :
    solve net inputs port = false := by rw [← exact_summary, report]; rfl

theorem principal (report : summary net port = some deps) (assumeInputs : List (Port size)) :
    (∀ inputs : Facts size, (∀ dst ∈ assumeInputs, inputs dst = true) → solve net inputs port = true) ↔
      ∀ dst ∈ deps, dst ∈ assumeInputs := by
  constructor
  · intro sufficient dst needed
    have solved := sufficient assumeInputs.contains (by intro site member; simpa using member)
    simpa using (requirements report _).mp solved dst needed
  · intro covers inputs given
    exact (requirements report inputs).mpr fun dst needed => given dst (covers dst needed)

theorem Connection.apply_summary (link : Connection net whole) (report : summary net port = some deps)
    (provided : ∀ dst ∈ deps, ∃ val, Receives whole (dst.rename link.embed) val) :
    ∃ val, Offers whole (port.rename link.embed) val := by
  apply link.sound (inputs := deps.contains)
  · intro dst _ member
    exact provided dst (by simpa using member)
  · exact (requirements report _).mpr fun dst member => by simpa using member

theorem dependency_input (report : summary net port = some deps) (dst : Port size)
    (member : dst ∈ deps) : Input net dst := by
  let mask : Facts size := fun site => decide (site.polarity net.agent = some .neg) &&
    decide (net.peer site = none)
  let all : Facts size := fun _ => true
  have field (site : Port size) (neg : site.polarity net.agent = some .neg) :
      read net all (solve net mask) site = read net mask (solve net mask) site := by
    unfold read
    cases wire : net.peer site <;> simp [all, mask, neg, wire]
  have closed : Below (transfer net all (solve net mask)) (solve net mask) := by
    intro site proof
    rw [← fixed net mask]
    cases site with
    | main node =>
      cases agent : net.agent node <;> simp [transfer, agent] at proof ⊢
      have neg (side : Side) : Port.polarity net.agent (.aux node side) = some .neg := by
        simp [Port.polarity, agent, Agent.aux]
      rwa [field _ (neg .first), field _ (neg .second)] at proof
    | aux node side =>
      cases agent : net.agent node <;> simp [transfer, agent] at proof ⊢
      rwa [field (.main node) (by simp [Port.polarity, agent, Agent.principal])] at proof
  have solved := least closed port ((requirements report all).mpr (fun _ _ => rfl))
  simpa [mask, Input] using (requirements report mask).mp solved dst member

theorem Connection.reflect (link : Connection net whole)
    (known : ∀ dst, Input net dst → (∃ val, Receives whole (dst.rename link.embed) val) → inputs dst = true)
    (offer : ∃ val, Offers whole (port.rename link.embed) val) : solve net inputs port = true := by
  have inferred := offers_iff.mpr offer
  clear offer
  unfold solve at inferred
  generalize (ports total).length = count at inferred
  induction count generalizing port with
  | zero => contradiction
  | succ count ih =>
    have field (dst : Port size) (neg : dst.polarity net.agent = some .neg)
        (seen : read whole empty (rounds whole empty count) (dst.rename link.embed) = true) :
        read net inputs (solve net inputs) dst = true := by
      unfold read at seen ⊢
      cases wire : net.peer dst with
      | some src => exact ih (port := src) (by simpa [link.wires wire] using seen)
      | none =>
        apply known dst ⟨neg, wire⟩
        cases connected : whole.peer (dst.rename link.embed) with
        | none => simp [connected, empty] at seen
        | some src =>
          have bound (depth : Nat) : Below (rounds whole empty depth) (solve whole empty) := by
            induction depth with
            | zero => intro site; simp [rounds]
            | succ _ prev => rw [← fixed whole empty]; exact monotone prev
          obtain ⟨val, evidence⟩ := offers_iff.mp (bound count src (by simpa [connected] using seen))
          exact ⟨val, src, connected, evidence⟩
    rw [← fixed net inputs]
    cases port with
    | main node =>
      change rounds whole empty (count + 1) (.main (link.embed node)) = true at inferred
      cases agent : net.agent node <;> simp [rounds, transfer, link.agents, agent] at inferred ⊢
      exact ⟨field _ (by simp [Port.polarity, agent, Agent.aux]) inferred.1,
        field _ (by simp [Port.polarity, agent, Agent.aux]) inferred.2⟩
    | aux node side =>
      change rounds whole empty (count + 1) (.aux (link.embed node) side) = true at inferred
      cases agent : net.agent node <;> simp [rounds, transfer, link.agents, agent] at inferred ⊢
      exact field _ (by simp [Port.polarity, agent, Agent.principal]) inferred

theorem Connection.summary_iff (link : Connection net whole) (report : summary net port = some deps) :
    (∃ val, Offers whole (port.rename link.embed) val) ↔
      ∀ dst ∈ deps, ∃ val, Receives whole (dst.rename link.embed) val := by
  classical
  refine ⟨?_, link.apply_summary report⟩
  intro offer dst member
  let actual : Facts size := fun site => decide (∃ val, Receives whole (site.rename link.embed) val)
  have solved := link.reflect (inputs := actual) (fun _ _ proof => decide_eq_true proof) offer
  exact of_decide_eq_true ((requirements report actual).mp solved dst member)

theorem Connection.blocked (link : Connection net whole) (report : summary net port = none) :
    ¬∃ val, Offers whole (port.rename link.embed) val := by
  intro offer
  have solved := link.reflect (inputs := fun _ => true) (fun _ _ _ => rfl) offer
  rw [Inference.blocked report] at solved
  contradiction

end Pine.Inference
