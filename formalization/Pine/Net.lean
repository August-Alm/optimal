namespace Pine

inductive Polarity where
  | pos | neg
  deriving DecidableEq, Repr

def Polarity.dual : Polarity → Polarity
  | .pos => .neg
  | .neg => .pos

@[simp] theorem Polarity.dual_dual (pol : Polarity) : pol.dual.dual = pol := by
  cases pol <;> rfl

inductive Side where
  | first | second
  deriving DecidableEq, Repr

inductive Op where
  | add | sub | mul | eq | lt
  deriving DecidableEq, Repr

abbrev Word := BitVec 60

def Op.eval (op : Op) (left right : Word) : Word :=
  match op with
  | .add => left + right
  | .sub => left - right
  | .mul => left * right
  | .eq => if left = right then 1 else 0
  | .lt => if left.toInt < right.toInt then 1 else 0

inductive Agent where
  | lam | app
  | dup (label : Nat) | sup (label : Nat)
  | ref (key : Nat) | num (value : Word)
  | opr (op : Op) (flipped : Bool)
  | swi
  | pair (tag : Nat)
  | case2 | select | erase | void
  deriving DecidableEq, Repr

def Agent.principal : Agent → Polarity
  | .app | .dup _ | .opr .. | .swi | .case2 | .select | .erase => .neg
  | .lam | .sup _ | .ref _ | .num _ | .pair _ | .void => .pos

def Agent.aux : Agent → Side → Option Polarity
  | .ref _, _ | .num _, _ | .erase, _ | .void, _ => none
  | .case2, .first => some .neg
  | .swi, .first => some .neg
  | .swi, .second => some .pos
  | .case2, .second | .select, _ => some .pos
  | .lam, .first | .app, .second | .opr .., .second | .dup _, _ => some .pos
  | .lam, .second | .app, .first | .opr .., .first | .sup _, _ | .pair _, _ => some .neg

inductive Port (size : Nat) where
  | main (node : Fin size)
  | aux (node : Fin size) (side : Side)
  deriving DecidableEq, Repr

variable {size : Nat}

def Port.polarity (agents : Fin size → Agent) : Port size → Option Polarity
  | .main node => some (agents node).principal
  | .aux node side => (agents node).aux side

/-- A partial matching. Only existing, oppositely polarized ports can be joined. -/
structure Net (size : Nat) where
  agent : Fin size → Agent
  peer : Port size → Option (Port size)
  reciprocal : ∀ {src dst}, peer src = some dst → peer dst = some src
  opposite : ∀ {src dst}, peer src = some dst →
    ∃ pol, src.polarity agent = some pol ∧ dst.polarity agent = some pol.dual

def Net.Boundary (net : Net size) (port : Port size) : Prop :=
  port.polarity net.agent ≠ none ∧ net.peer port = none

def Net.Active (net : Net size) (negative positive : Fin size) : Prop :=
  (net.agent negative).principal = .neg ∧ net.peer (.main negative) = some (.main positive)

theorem Net.no_self_wire (net : Net size) (port : Port size) : net.peer port ≠ some port := by
  intro connected
  obtain ⟨pol, left, right⟩ := net.opposite connected
  cases pol <;> simp_all [Polarity.dual]

end Pine
