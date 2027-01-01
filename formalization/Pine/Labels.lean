import Pine.Advance

namespace Pine.Labels

abbrev Choices := Nat → List Side

def write (choices : Choices) (label : Nat) (stack : List Side) : Choices :=
  fun key => if key = label then stack else choices key

def push (choices : Choices) (label : Nat) (side : Side) : Choices :=
  write choices label (side :: choices label)

def select (choices : Choices) (label : Nat) : Option (Side × Choices) :=
  match choices label with
  | [] => none
  | side :: rest => some (side, write choices label rest)

theorem cancel (choices : Choices) (label : Nat) (side : Side) :
    select (push choices label side) label = some (side, choices) := by
  have restore : write (push choices label side) label (choices label) = choices := by
    funext key
    by_cases eq : key = label <;> simp [write, push, eq]
  unfold select
  rw [show push choices label side label = side :: choices label by simp [push, write]]
  exact congrArg (fun state => some (side, state)) restore

theorem swap (choices : Choices) {left right : Nat} (different : left ≠ right) (side : Side) :
    select (push choices left side) right =
      (select choices right).map (fun (branch, rest) => (branch, push rest left side)) := by
  unfold select
  rw [show push choices left side right = choices right by simp [push, write, Ne.symm different]]
  cases choices right with
  | nil => rfl
  | cons branch rest =>
    have eq : write (push choices left side) right rest = push (write choices right rest) left side := by
      funext key
      by_cases hit : key = left
      · subst key; simp [push, write, different]
      · simp [push, write, hit]
    exact congrArg (fun state => some (branch, state)) eq

variable {size next : Nat} {defs : Definitions} {net : Net size} {after : Net next}

theorem annihilate (step : Step defs net after) {src dst : Port size} {here there : Port next}
    {label : Nat} (fan : net.agent step.cut.neg = .dup label)
    (sup : net.agent step.cut.pos = .sup label) (side : Side)
    (start : step.image src = some here) (finish : step.image dst = some there)
    (input : net.peer src = some (.aux step.cut.neg side))
    (output : net.peer (.aux step.cut.pos side) = some dst) :
    after.peer here = some there := by
  have split : step.cut.split net := by
    rw [Cut.split, fan, sup]
    exact .fans label
  exact (step.wiring start _).mpr ⟨dst, .across split (.inl ⟨rfl, rfl⟩) input (.wire output), finish⟩

theorem square {cut : Cut size next} {extra fresh} (rule : Local defs net after cut extra fresh)
  {left right : Nat} (different : left ≠ right)
  (fan : net.agent cut.neg = .dup left) (sup : net.agent cut.pos = .sup right) :
  Nonempty (Square after cut (fun _ => .sup right) (fun _ => .dup left)) := by
  cases rule with
  | splice split =>
    rw [Cut.split, fan, sup] at split
    cases split
    exact False.elim (different rfl)
  | commute commute grid =>
    rw [fan, sup] at commute
    cases commute
    exact ⟨grid⟩
  | copy _ _ number => rw [sup] at number; contradiction
  | eval _ op | flip _ _ op | dispatch _ op | discard _ _ op => rw [fan] at op; contradiction
  | unfold _ _ ref => rw [sup] at ref; contradiction

abbrev Outcome (size : Nat) := Option (Port size × Choices)

def walk (net : Net size) : Nat → Port size → Choices → Outcome size
  | 0, src, choices => (net.peer src).map (fun dst => (dst, choices))
  | count + 1, src, choices =>
    match net.peer src with
    | some (.aux node side) =>
      match net.agent node with
      | .dup label => walk net count (.main node) (push choices label side)
      | _ => none
    | some (.main node) =>
      match net.agent node with
      | .sup label => (select choices label).bind fun (side, rest) =>
          walk net count (.aux node side) rest
      | _ => none
    | none => none

def residual (step : Step defs net after) (result : Outcome size) : Outcome next :=
  result.bind fun (port, rest) => (step.image port).map (fun target => (target, rest))

theorem cancel_walk (step : Step defs net after) {src dst : Port size} {here there : Port next}
    {label : Nat} (fan : net.agent step.cut.neg = .dup label)
    (sup : net.agent step.cut.pos = .sup label) (side : Side) (choices : Choices)
    (start : step.image src = some here) (finish : step.image dst = some there)
    (input : net.peer src = some (.aux step.cut.neg side))
    (output : net.peer (.aux step.cut.pos side) = some dst) :
    walk after 0 here choices = residual step (walk net 2 src choices) := by
  have joined := annihilate step fan sup side start finish input output
  simp [walk, input, fan, step.active.2, sup, cancel, output, joined, residual, finish]

theorem commute_walk (step : Step defs net after) {src : Port size} {here : Port next}
    {left right : Nat} (different : left ≠ right)
    (fan : net.agent step.cut.neg = .dup left) (sup : net.agent step.cut.pos = .sup right)
    (side : Side) (choices : Choices) (start : step.image src = some here)
    (input : net.peer src = some (.aux step.cut.neg side))
    (external : ∀ branch rest, select choices right = some (branch, rest) →
      ∃ dst there, net.peer (.aux step.cut.pos branch) = some dst ∧
      step.image dst = some there) :
    walk after 2 here choices = residual step (walk net 2 src choices) := by
  obtain ⟨grid⟩ := square step.rule different fan sup
  have distinct : step.cut.pos ≠ step.cut.neg := by
    intro eq
    rw [eq, fan] at sup
    contradiction
  have mapped : step.image (.aux step.cut.neg side) = some (.main (grid.col side)) := by
    simp [Step.image, Cut.image, grid.left]
  have enter := (step.wiring start _).mpr ⟨_, .wire input, mapped⟩
  cases choice : select choices right with
  | none => simp [walk, enter, grid.colAgent, input, fan, step.active.2, sup, swap choices different, choice, residual]
  | some selected =>
    obtain ⟨branch, rest⟩ := selected
    obtain ⟨dst, there, output, finish⟩ := external branch rest choice
    have back : step.image (.aux step.cut.pos branch) = some (.main (grid.row branch)) := by
      simp [Step.image, Cut.image, distinct, grid.right]
    have leave := (step.wiring back _).mpr ⟨_, .wire output, finish⟩
    simp [walk, enter, grid.colAgent, grid.cross, grid.rowAgent, leave, input, fan,
      step.active.2, sup, swap choices different, choice, output, residual, finish]

theorem unresolved (step : Step defs net after) {src : Port size} {here : Port next}
    {left right : Nat} (different : left ≠ right)
    (fan : net.agent step.cut.neg = .dup left) (sup : net.agent step.cut.pos = .sup right)
    (side : Side) (choices : Choices) (missing : choices right = [])
    (start : step.image src = some here) (input : net.peer src = some (.aux step.cut.neg side)) :
    walk net 2 src choices = none ∧ walk after 2 here choices = none := by
  have absent : select choices right = none := by simp [select, missing]
  have blocked : walk net 2 src choices = none := by
    simp [walk, input, fan, step.active.2, sup, swap choices different, absent]
  have same := commute_walk step different fan sup side choices start input
    (by intro branch rest selected; rw [absent] at selected; contradiction)
  exact ⟨blocked, by rw [same, blocked]; rfl⟩

end Pine.Labels
