import Pine.Stability

namespace Pine

variable {size next : Nat}

def Port.node : Port size → Fin size
  | .main index | .aux index _ => index

def Port.atNode (port : Port size) (index : Fin next) : Port next :=
  match port with
  | .main _ => .main index
  | .aux _ side => .aux index side

def Op.apply (op : Op) (flipped : Bool) (first second : Word) : Word :=
  if flipped then op.eval second first else op.eval first second

/-- The two old principal nodes and the sockets exposed by their replacement. -/
structure Cut (size next : Nat) where
  neg : Fin size
  pos : Fin size
  left : Side → Option (Port next)
  right : Side → Option (Port next)

/-- A commutation square: columns replace the negative agent's outputs,
    rows replace the positive agent's inputs. -/
structure Square (after : Net next) (cut : Cut size next)
    (columns rows : Side → Agent) where
  col : Side → Fin next
  row : Side → Fin next
  colAgent : ∀ side, after.agent (col side) = columns side
  rowAgent : ∀ side, after.agent (row side) = rows side
  left : ∀ side, cut.left side = some (.main (col side))
  right : ∀ side, cut.right side = some (.main (row side))
  cross : ∀ side field, after.peer (.aux (col side) field) = some (.aux (row field) side)

inductive Annihilate : Agent → Agent → Prop where
  | beta : Annihilate .app .lam
  | fields : Annihilate .select (.pair 0)
  | discard (word : Word) : Annihilate .erase (.num word)
  | cancel : Annihilate .erase .void
  | discardRef (key : Nat) : Annihilate .erase (.ref key)
  | fans (label : Nat) : Annihilate (.dup label) (.sup label)

inductive Commute : Agent → Agent → (Side → Agent) → (Side → Agent) → Prop where
  | pair (label tag : Nat) : Commute (.dup label) (.pair tag)
      (fun _ => .pair tag) (fun _ => .dup label)
  | fans {left right : Nat} : left ≠ right → Commute (.dup left) (.sup right)
      (fun _ => .sup right) (fun _ => .dup left)
  | lam (label : Nat) : Commute (.dup label) .lam (fun _ => .lam)
      (fun side => match side with | .first => .sup label | .second => .dup label)
  | app (label : Nat) : Commute .app (.sup label)
      (fun side => match side with | .first => .dup label | .second => .sup label)
      (fun _ => .app)
  | swi (label : Nat) : Commute .swi (.sup label)
      (fun side => match side with | .first => .dup label | .second => .sup label)
      (fun _ => .swi)
  | opr (op : Op) (flipped : Bool) (label : Nat) : Commute (.opr op flipped) (.sup label)
      (fun side => match side with | .first => .dup label | .second => .sup label)
      (fun _ => .opr op flipped)

structure Body where
  size : Nat
  net : Net size
  root : Port size
  positive : root.polarity net.agent = some .pos
  boundary : net.Boundary root
  closed : ∀ port, net.Boundary port → port = root

abbrev Definitions := Nat → Option Body

def Port.rename (port : Port size) (embed : Fin size → Fin next) : Port next :=
  port.atNode (embed port.node)

def Agent.relabel (rename : Nat → Nat) : Agent → Agent
  | .dup label => .dup (rename label)
  | .sup label => .sup (rename label)
  | agent => agent

/-- Instantiate a closed body at a fresh copy of the requesting agent.
    Equal fan identities in the body stay equal, but cannot alias a caller fan. -/
structure Instance (body : Body) (before : Net size) (after : Net next) (request : Fin next) where
  embed : Fin body.size → Fin next
  rename : Nat → Nat
  distinct : ∀ {a b}, rename a = rename b → a = b
  fresh : ∀ node label, before.agent node ≠ .dup (rename label) ∧ before.agent node ≠ .sup (rename label)
  agents : ∀ node, after.agent (embed node) = (body.net.agent node).relabel rename
  wires : ∀ src dst, body.net.peer src = some dst →
    after.peer (src.rename embed) = some (dst.rename embed)
  connect : after.peer (.main request) = some (body.root.rename embed)

def Side.tag : Side → Nat
  | .first => 1
  | .second => 2

def Side.other : Side → Side
  | .first => .second
  | .second => .first

structure Dispatch (after : Net next) (cut : Cut size next) (chosen : Side) where
  split : Fin next
  call : Fin next
  payload : Fin next
  unused : Fin next
  selector : after.agent split = .select
  apply : after.agent call = .app
  product : after.agent payload = .pair 0
  discard : after.agent unused = .erase
  handler : after.peer (.aux split chosen) = some (.main call)
  skip : after.peer (.aux split chosen.other) = some (.main unused)
  argument : after.peer (.aux call .first) = some (.main payload)
  handlers : cut.left .first = some (.main split)
  result : cut.left .second = some (.aux call .second)
  fields : ∀ side, cut.right side = some (.aux payload side)

inductive Discard : Agent → Agent → Prop where
  | pair (tag : Nat) : Discard (.pair tag) .erase
  | lam : Discard .lam .void

def Cut.split (cut : Cut size next) (before : Net size) : Prop :=
  Annihilate (before.agent cut.neg) (before.agent cut.pos)

/-- `extra` is the consumed second operand, if any. The list enumerates all
    new agents, so the frame can require disjointness and exact coverage. -/
inductive Local (defs : Definitions) (before : Net size) (after : Net next)
    (cut : Cut size next) : Option (Fin size) → List (Fin next) → Prop where
  | splice : cut.split before → cut.left = (fun _ => none) → cut.right = (fun _ => none) →
      Local defs before after cut none []
  | commute {cols rows} : Commute (before.agent cut.neg) (before.agent cut.pos) cols rows →
      (grid : Square after cut cols rows) →
      Local defs before after cut none [grid.col .first, grid.col .second, grid.row .first, grid.row .second]
  | copy {label word} (copies : Side → Fin next) :
      before.agent cut.neg = .dup label → before.agent cut.pos = .num word →
      (∀ side, after.agent (copies side) = .num word) →
      (∀ side, cut.left side = some (.main (copies side))) → cut.right = (fun _ => none) →
      Local defs before after cut none [copies .first, copies .second]
  | eval {op flipped first second operand} (result : Fin next) :
      before.agent cut.neg = .opr op flipped → before.agent cut.pos = .num first →
      before.peer (.aux cut.neg .first) = some (.main operand) → before.agent operand = .num second →
      after.agent result = .num (op.apply flipped first second) →
      cut.left .first = none → cut.left .second = some (.main result) → cut.right = (fun _ => none) →
      Local defs before after cut (some operand) [result]
  | flip {op flipped first} (operator literal : Fin next) :
      before.agent cut.neg = .opr op flipped → before.agent cut.pos = .num first →
      (∀ node word, before.peer (.aux cut.neg .first) = some (.main node) → before.agent node ≠ .num word) →
      after.agent operator = .opr op (!flipped) → after.agent literal = .num first →
      after.peer (.aux operator .first) = some (.main literal) →
      cut.left .first = some (.main operator) → cut.left .second = some (.aux operator .second) →
      cut.right = (fun _ => none) → Local defs before after cut none [operator, literal]
    | dispatch {chosen : Side} (layout : Dispatch after cut chosen) :
      before.agent cut.neg = .case2 → before.agent cut.pos = .pair chosen.tag →
      Local defs before after cut none [layout.split, layout.call, layout.payload, layout.unused]
    | discard {head} (first second : Fin next) :
      before.agent cut.neg = .erase → Discard (before.agent cut.pos) head →
      after.agent first = head → after.agent second = .erase → cut.left = (fun _ => none) →
      cut.right .first = some (.main first) → cut.right .second = some (.main second) →
      Local defs before after cut none [first, second]
    | unfold {key body} (request : Fin next) (inst : Instance body before after request) :
      before.agent cut.pos = .ref key → defs key = some body →
      after.agent request = before.agent cut.neg →
      (∀ side, cut.left side = some (.aux request side)) → cut.right = (fun _ => none) →
      before.agent cut.neg ≠ .erase →
      Local defs before after cut none (request :: (List.finRange body.size).map inst.embed)

inductive Route (before : Net size) (cut : Cut size next) : Port size → Port size → Prop where
  | wire {src dst} : before.peer src = some dst → Route before cut src dst
  | across {src dst side first second} : cut.split before →
      ((first = cut.neg ∧ second = cut.pos) ∨ (first = cut.pos ∧ second = cut.neg)) →
      before.peer src = some (.aux first side) → Route before cut (.aux second side) dst →
      Route before cut src dst

def Cut.image (cut : Cut size next) (keep : Fin size → Option (Fin next))
    (port : Port size) : Option (Port next) :=
  match port with
  | .main node => (keep node).map Port.main
  | .aux node side =>
    if node = cut.neg then cut.left side else if node = cut.pos then cut.right side
    else (keep node).map fun index => .aux index side

/-- A graph rewrite witness. There are no modal premises in the step relation. -/
structure Step (defs : Definitions) (before : Net size) (after : Net next) where
  cut : Cut size next
  active : before.Active cut.neg cut.pos
  extra : Option (Fin size)
  fresh : List (Fin next)
  rule : Local defs before after cut extra fresh
  keep : Fin size → Option (Fin next)
  removed : ∀ node, keep node = none ↔ node = cut.neg ∨ node = cut.pos ∨ extra = some node
  unchanged : ∀ {node index}, keep node = some index → after.agent index = before.agent node
  injective : ∀ {a b index}, keep a = some index → keep b = some index → a = b
  distinct : fresh.Nodup
  partition : ∀ index, index ∈ fresh ↔ ¬∃ node, keep node = some index
  wiring : ∀ {src target}, cut.image keep src = some target → ∀ other,
    after.peer target = some other ↔ ∃ dst, Route before cut src dst ∧ cut.image keep dst = some other

end Pine
