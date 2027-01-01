import Pine.Operational

namespace Pine.Separation

structure Worker (Site : Type) where
  size : Nat
  net : Net size
  slot : Fin size → Nat
  unique : ∀ {first second}, slot first = slot second → first = second
  root : Site
  result : Option Word

variable {Site : Type} {expose : Site → Option (Layer Site)} {owner : Nat → Side}
    {defs : Definitions} {side : Side} {current next : Worker Site}

def Owned (owner : Nat → Side) (side : Side) (worker : Worker Site) : Prop :=
  ∀ node, owner (worker.slot node) = side

def Ready (expose : Site → Option (Layer Site)) (worker : Worker Site) : Prop :=
  ∃ val, Represents expose worker.root val

abbrev World (Site : Type) := Side → Worker Site

def Separated (owner : Nat → Side) (expose : Site → Option (Layer Site)) (world : World Site) : Prop :=
  ∀ lane, Owned owner lane (world lane) ∧ Ready expose (world lane)

variable {world : World Site}

theorem Separated.disjoint (safe : Separated owner expose world)
    (left : Fin (world .first).size) (right : Fin (world .second).size) :
    (world .first).slot left ≠ (world .second).slot right := by
  intro alias
  have same := (safe .first).1 left
  rw [alias, (safe .second).1 right] at same
  contradiction

inductive Action (defs : Definitions) (owner : Nat → Side) (expose : Site → Option (Layer Site))
    (side : Side) : Worker Site → Worker Site → Prop where
  | rewrite {src dst} (step : Step defs src.net dst.net)
      (keep : ∀ node index, step.keep node = some index → dst.slot index = src.slot node)
      (fresh : ∀ index, index ∈ step.fresh → owner (dst.slot index) = side)
      (root : dst.root = src.root) (result : dst.result = src.result) : Action defs owner expose side src dst
  | read (src : Worker Site) (query : Query) (word : Word)
      (run : query.run expose src.root = some word) :
      Action defs owner expose side src {src with result := some word}

theorem Action.preserves (act : Action defs owner expose side current next)
    (safe : Owned owner side current ∧ Ready expose current) :
    Owned owner side next ∧ Ready expose next := by
  cases act with
  | read => exact safe
  | rewrite step keep fresh root =>
    constructor
    · intro index
      by_cases retained : ∃ node, step.keep node = some index
      · obtain ⟨node, kept⟩ := retained
        rw [keep node index kept]
        exact safe.1 node
      · exact fresh index ((step.partition index).mpr retained)
    · unfold Ready
      rw [root]
      exact safe.2

def put (world : World Site) (side : Side) (worker : Worker Site) : World Site :=
  fun lane => if lane = side then worker else world lane

theorem Separated.advance (safe : Separated owner expose world)
    (act : Action defs owner expose side (world side) next) :
    Separated owner expose (put world side next) := by
  intro lane
  by_cases same : lane = side
  · subst lane
    simpa [put] using act.preserves (safe side)
  · simpa [put, same] using safe lane

theorem diamond {left right : Worker Site} (safe : Separated owner expose world)
    (first : Action defs owner expose .first (world .first) left)
    (second : Action defs owner expose .second (world .second) right) :
    Action defs owner expose .second (put world .first left .second) right ∧
    Action defs owner expose .first (put world .second right .first) left ∧
    put (put world .first left) .second right = put (put world .second right) .first left ∧
    Separated owner expose (put (put world .first left) .second right) := by
  refine ⟨second, first, ?_, (safe.advance first).advance (side := .second) second⟩
  funext lane
  cases lane <;> rfl

end Pine.Separation
