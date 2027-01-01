import Pine.Modal

namespace Pine

variable {size : Nat} {net : Net size} {src : Port size} {value : Value}

/-- One unit per visited node, including fan hops. Both fields share the remaining budget. -/
def Net.certify (net : Net size) (fuel : Nat) (port : Port size) : Option (Value × Nat) :=
  match fuel with
  | 0 => none
  | remaining + 1 =>
    match port with
    | .aux node _ => do
      let .dup _ := net.agent node | none
      let input ← net.peer (.main node)
      net.certify remaining input
    | .main node =>
      match net.agent node with
      | .num word => some (.num word, remaining)
      | .pair tag => do
        let left ← net.peer (.aux node .first)
        let right ← net.peer (.aux node .second)
        let (first, rest) ← net.certify remaining left
        let (second, final) ← net.certify (min rest remaining) right
        return (.pair tag first second, final)
      | _ => none
termination_by fuel
decreasing_by all_goals omega

theorem Net.certify_sound {fuel rest : Nat} (checked : net.certify fuel src = some (value, rest)) :
    Offers net src value ∧ rest < fuel := by
  induction fuel using Nat.strongRecOn generalizing src value rest with
  | ind fuel ih =>
    cases fuel with
    | zero => simp [certify] at checked
    | succ remaining =>
      cases src with
      | aux node side =>
        cases agent : net.agent node <;> simp [certify, agent, Option.bind_eq_some_iff] at checked
        obtain ⟨input, wire, ok⟩ := checked
        obtain ⟨offer, bound⟩ := ih remaining (by omega) ok
        exact ⟨.dup side agent wire offer, by omega⟩
      | main node =>
        cases agent : net.agent node <;> simp [certify, agent, Option.bind_eq_some_iff] at checked
        case num =>
          obtain ⟨rfl, rfl⟩ := checked
          exact ⟨.num agent, by omega⟩
        case pair =>
          obtain ⟨left, wireL, right, wireR, first, mid, okL, second, okR, rfl⟩ := checked
          obtain ⟨fst, _⟩ := ih remaining (by omega) okL
          obtain ⟨snd, bound⟩ := ih (min mid remaining) (by omega) okR
          exact ⟨.pair agent wireL fst wireR snd, by omega⟩

theorem Offers.certify (proof : Offers net src value) :
    ∃ cost, ∀ spare, net.certify (cost + spare) src = some (value, spare) := by
  induction proof with
  | num agent =>
    refine ⟨1, fun spare => ?_⟩
    rw [Nat.add_comm]
    simp [Net.certify, agent]
  | dup side agent wire _ ih =>
    obtain ⟨cost, checked⟩ := ih
    refine ⟨cost + 1, fun spare => ?_⟩
    rw [show cost + 1 + spare = cost + spare + 1 by omega]
    simp [Net.certify, agent, wire, checked]
  | pair agent wireL _ wireR _ ihL ihR =>
    obtain ⟨left, first⟩ := ihL
    obtain ⟨right, second⟩ := ihR
    refine ⟨left + right + 1, fun spare => ?_⟩
    rw [show left + right + 1 + spare = left + (right + spare) + 1 by omega]
    rw [Net.certify]
    simp [agent, wireL, wireR, first, Nat.min_eq_left (show right + spare ≤ left + (right + spare) by omega), second]

end Pine
