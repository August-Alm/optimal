import Pine.Stability

namespace Pine.Inference

variable {size : Nat}

abbrev Facts (size : Nat) := Port size → Bool

def ports (size : Nat) : List (Port size) :=
  (List.finRange size).flatMap fun node => [.main node, .aux node .first, .aux node .second]

theorem mem_ports (port : Port size) : port ∈ ports size := by
  cases port with
  | main => simp [ports]
  | aux _ side => cases side <;> simp [ports]

def Below (lower upper : Facts size) : Prop := ∀ port, lower port = true → upper port = true

def read (net : Net size) (inputs facts : Facts size) (dst : Port size) : Bool :=
  match net.peer dst with
  | some src => facts src
  | none => inputs dst

def transfer (net : Net size) (inputs facts : Facts size) : Facts size
  | .main node => match net.agent node with
    | .num _ => true
    | .pair _ => read net inputs facts (.aux node .first) && read net inputs facts (.aux node .second)
    | _ => false
  | .aux node _ => match net.agent node with
    | .dup _ => read net inputs facts (.main node)
    | _ => false

variable {net : Net size} {inputs facts more : Facts size}

theorem monotone (sub : Below facts more) :
    Below (transfer net inputs facts) (transfer net inputs more) := by
  have grow (dst : Port size) : read net inputs facts dst = true → read net inputs more dst = true := by
    unfold read
    cases net.peer dst with
    | none => exact id
    | some src => exact sub src
  intro port
  cases port with
  | main node =>
    cases agent : net.agent node <;> simp [transfer, agent]
    exact fun left right => ⟨grow _ left, grow _ right⟩
  | aux node side => cases agent : net.agent node <;> simp [transfer, agent]; exact grow _

def rounds (net : Net size) (inputs : Facts size) : Nat → Facts size
  | 0 => fun _ => false
  | count + 1 => transfer net inputs (rounds net inputs count)

theorem increasing (count : Nat) : Below (rounds net inputs count) (rounds net inputs (count + 1)) := by
  induction count with
  | zero => intro port; simp [rounds]
  | succ _ ih => exact monotone ih

private def missing (facts : Facts size) (sites : List (Port size)) : Nat :=
  (sites.filter fun port => !facts port).length

private theorem decrease (sub : Below facts more) (sites : List (Port size)) :
    missing more sites ≤ missing facts sites ∧
    (missing more sites = missing facts sites → ∀ port ∈ sites, facts port = more port) := by
  induction sites with
  | nil => simp [missing]
  | cons head tail ih =>
    obtain ⟨bound, same⟩ := ih
    have atHead := sub head
    unfold missing at *
    cases old : facts head <;> cases new : more head <;>
      simp [old, new] at atHead ⊢ <;> first | exact ⟨bound, same⟩ | omega

def solve (net : Net size) (inputs : Facts size) : Facts size :=
  rounds net inputs (ports size).length

theorem fixed (net : Net size) (inputs : Facts size) :
    transfer net inputs (solve net inputs) = solve net inputs := by
  have progress (count : Nat) : rounds net inputs (count + 1) = rounds net inputs count ∨
      missing (rounds net inputs count) (ports size) + count ≤ (ports size).length := by
    induction count with
    | zero => right; exact List.length_filter_le _ _
    | succ count ih =>
      rcases ih with done | bound
      · left; exact congrArg (transfer net inputs) done
      obtain ⟨le, same⟩ := decrease (increasing (net := net) (inputs := inputs) count) (ports size)
      by_cases equal : missing (rounds net inputs (count + 1)) (ports size) =
          missing (rounds net inputs count) (ports size)
      · left; exact congrArg (transfer net inputs) (funext fun port => (same equal port (mem_ports port)).symm)
      · right; omega
  let count := (ports size).length
  rcases progress count with done | bound
  · exact done
  obtain ⟨le, same⟩ := decrease (increasing (net := net) (inputs := inputs) count) (ports size)
  exact funext fun port => (same (by unfold count at *; omega) port (mem_ports port)).symm

theorem least (closed : Below (transfer net inputs facts) facts) : Below (solve net inputs) facts := by
  unfold solve
  generalize (ports size).length = count
  induction count with
  | zero => intro port; simp [rounds]
  | succ _ ih => exact fun port proof => closed port (monotone ih port proof)

end Pine.Inference
