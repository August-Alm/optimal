import Pine.Backward

namespace Pine.Recursive

abbrev Route := List (Nat × Side)

structure Machine (State : Type) where
  step : State → Nat → Side → Option State

variable {State Site : Type} (machine : Machine State)

def needs (start : Option State) : Route → Bool
  | [] => start.isSome
  | (tag, side) :: rest => needs (start.bind fun state => machine.step state tag side) rest

variable (expose : Site → Option (Layer Site))

def Known (site : Site) : Route → Prop
  | [] => True
  | (tag, side) :: rest => ∃ left right, expose site = some (.pair tag left right) ∧
      Known (if side = .first then left else right) rest

inductive Accepts : Option State → Site → Prop where
  | unused {site} : Accepts none site
  | number {site state word} : expose site = some (.num word) → Accepts (some state) site
  | pair {site state tag left right} : expose site = some (.pair tag left right) →
      Accepts (machine.step state tag .first) left →
      Accepts (machine.step state tag .second) right → Accepts (some state) site

theorem unused (route : Route) : needs machine none route = false := by
  induction route with
  | nil => rfl
  | cons edge rest ih => cases edge; exact ih

theorem sound {start : Option State} {site : Site} {route : Route}
    (success : Accepts machine expose start site) (known : Known expose site route)
    (required : needs machine start route) :
    (probePath expose site (route.map Prod.snd)).isSome := by
  induction success generalizing route with
  | unused => simp [unused] at required
  | number found =>
    cases route with
    | nil => simp [probePath, found]
    | cons edge rest => cases edge; simp [Known, found] at known
  | pair found first second ihFirst ihSecond =>
    cases route with
    | nil => simp [probePath, found]
    | cons edge rest =>
      obtain ⟨tag, side⟩ := edge
      simp only [Known] at known
      obtain ⟨left, right, same, tail⟩ := known
      rw [found] at same
      cases same
      cases side
      · simpa [probePath, found] using ihFirst tail required
      · simpa [probePath, found] using ihSecond tail required

def inspect : Machine Unit := ⟨fun _ _ _ => none⟩

inductive Action (Fn : Type) where
  | skip
  | force
  | forward (outputTag : Nat) (field : Side)
  | recurse (callee : Fn) (outputTag : Nat) (field : Side)
  | strictCall (callee : Fn)

inductive Demand (Fn State : Type) where
  | layer
  | pass (state : State)
  | call (fn : Fn) (state : Option State)

variable {Fn : Type} (rules : Fn → Nat → Side → Action Fn)

def transfer (out : Option State) : Action Fn → Option (Demand Fn State)
  | .skip => none
  | .force => some .layer
  | .forward tag side => (out.bind fun state => machine.step state tag side).map .pass
  | .recurse callee tag side =>
      (out.bind fun state => machine.step state tag side).map fun child => .call callee (some child)
  | .strictCall callee => some (.call callee none)

def infer : Machine (Demand Fn State) where
  step state tag side := match state with
    | .layer => none
    | .pass out => (machine.step out tag side).map .pass
    | .call fn out => transfer machine out (rules fn tag side)

inductive Tree where
  | missing
  | num (word : Word)
  | pair (tag : Nat) (left right : Tree)

def Tree.read : Tree → Option (Layer Tree)
  | .missing => none
  | .num word => some (.num word)
  | .pair tag left right => some (.pair tag left right)

inductive Field (Fn : Type) where
  | ignore
  | inspect
  | copy
  | map (callee : Fn)
  | strict (callee : Fn)

structure Clause (Fn : Type) where
  tag : Nat
  fields : Side → Field Fn

variable (program : Fn → Nat → Clause Fn)

def compile (fn : Fn) (tag : Nat) (side : Side) : Action Fn :=
  let clause := program fn tag
  match clause.fields side with
  | .ignore => .skip
  | .inspect => .force
  | .copy => .forward clause.tag side
  | .map callee => .recurse callee clause.tag side
  | .strict callee => .strictCall callee

inductive Evaluates : Field Fn → Tree → Tree → Prop where
  | ignore {input} : Evaluates .ignore input .missing
  | inspect {input} : input.read.isSome → Evaluates .inspect input .missing
  | copy {input} : Evaluates .copy input input
  | delayed {input callee} : Evaluates (.map callee) input .missing
  | force {input result callee} : Evaluates (.map callee) input result →
      result.read.isSome → Evaluates (.strict callee) input .missing
  | call {fn tag left right first second} :
      Evaluates ((program fn tag).fields .first) left first →
      Evaluates ((program fn tag).fields .second) right second →
      Evaluates (.map fn) (.pair tag left right) (.pair (program fn tag).tag first second)

theorem pass {tree : Tree} {state : Option State}
    (read : Accepts machine Tree.read state tree) :
    Accepts (infer machine rules) Tree.read (state.map Demand.pass) tree := by
  induction read with
  | unused => exact .unused
  | number found => exact .number found
  | pair found _ _ first second => exact .pair found first second

def inputState (state : Option State) : Field Fn → Option (Demand Fn State)
  | .ignore => none
  | .inspect => some .layer
  | .copy => state.map .pass
  | .map callee => state.map fun child => .call callee (some child)
  | .strict callee => some (.call callee none)

theorem step_eq (fn : Fn) (tag : Nat) (side : Side) (out : Option State) :
    (infer machine (compile program)).step (.call fn out) tag side =
      inputState (out.bind fun state => machine.step state (program fn tag).tag side)
        ((program fn tag).fields side) := by
  simp only [infer, compile]
  cases (program fn tag).fields side <;> rfl

def request (strict : Bool) (state : Option State) (field : Field Fn) : Option (Demand Fn State) :=
  match strict, field with
  | true, .map fn => some (.call fn state)
  | _, _ => inputState state field

theorem inferred {field : Field Fn} {input output : Tree} {state : Option State} {strict : Bool}
    (evaluation : Evaluates program field input output)
    (forced : strict = true → output.read.isSome)
    (read : Accepts machine Tree.read state output) :
    Accepts (infer machine (compile program)) Tree.read (request strict state field) input := by
  induction evaluation generalizing state strict with
  | ignore => cases strict <;> exact .unused
  | inspect present =>
    rename_i tree
    have eq : request (Fn := Fn) strict state .inspect = some .layer := by cases strict <;> rfl
    rw [eq]
    cases tree with
    | missing => contradiction
    | num => exact .number rfl
    | pair => exact .pair rfl .unused .unused
  | copy => cases strict <;> exact pass machine (compile program) read
  | delayed =>
    cases strict with
    | true => exact False.elim (by have := forced rfl; contradiction)
    | false => cases read with
      | unused => exact .unused
      | number found | pair found => contradiction
  | force inner present ih =>
    cases strict <;> exact ih (strict := true) (fun _ => present) .unused
  | call first second ihFirst ihSecond =>
    cases read with
    | unused =>
      cases strict with
      | false => exact .unused
      | true =>
        simp only [request]
        apply Accepts.pair rfl
        · rw [step_eq]; exact ihFirst (strict := false) (by simp) .unused
        · rw [step_eq]; exact ihSecond (strict := false) (by simp) .unused
    | number found => simp [Tree.read] at found
    | pair found left right =>
      cases found
      cases strict <;> simp only [request, inputState, Option.map_some] <;> apply Accepts.pair rfl
      all_goals rw [step_eq]
      all_goals first | exact ihFirst (strict := false) (by simp) left | exact ihSecond (strict := false) (by simp) right

end Pine.Recursive
