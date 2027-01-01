import Pine.Demand

namespace Pine

inductive Use (Site : Type) where
  | unused
  | inspect
  | query (body : Query)
  | both (left right : Use Site)
  | alternative (left right : Use Site)
  | field (side : Side) (body : Use Site)
  | enclosed (parent : Site) (side : Side) (body : Use Site)

namespace Use

variable {Site : Type} (expose : Site → Option (Layer Site))

def accepts (site : Site) : Use Site → Prop
  | .unused => True
  | .inspect => (expose site).isSome
  | .query body => (body.run expose site).isSome
  | .both left right => left.accepts site ∧ right.accepts site
  | .alternative left right => left.accepts site ∨ right.accepts site
  | .field side body => ∃ tag left right, expose site = some (.pair tag left right) ∧
      body.accepts (if side = .first then left else right)
  | .enclosed parent side body => ∃ tag left right, expose parent = some (.pair tag left right) ∧
      site = (if side = .first then left else right) ∧ body.accepts parent

def needs (path : List Side) : Use Site → Bool
  | .unused => false
  | .inspect => path.isEmpty
  | .query body => body.requiresPath path
  | .both left right => left.needs path || right.needs path
  | .alternative left right => left.needs path && right.needs path
  | .field side body => match path with
    | [] => true
    | next :: rest => decide (side = next) && body.needs rest
  | .enclosed _ side body => body.needs (side :: path)

theorem sound (use : Use Site) (site : Site) (path : List Side)
    (success : use.accepts expose site) (required : use.needs path) :
    (probePath expose site path).isSome := by
  induction use generalizing site path with
  | unused => simp [needs] at required
  | inspect =>
    cases path with
    | nil => simpa [accepts, probePath] using success
    | cons => simp [needs] at required
  | query body => exact body.required expose site path required success
  | both left right ihLeft ihRight =>
    simp only [accepts] at success
    simp [needs] at required
    rcases required with first | second
    · exact ihLeft _ _ success.1 first
    · exact ihRight _ _ success.2 second
  | alternative left right ihLeft ihRight =>
    simp only [accepts] at success
    simp [needs] at required
    rcases success with first | second
    · exact ihLeft _ _ first required.1
    · exact ihRight _ _ second required.2
  | field side body ih =>
    simp only [accepts] at success
    obtain ⟨tag, left, right, found, child⟩ := success
    cases path with
    | nil => simp [probePath, found]
    | cons next rest =>
      simp [needs] at required
      obtain ⟨rfl, inner⟩ := required
      simp only [probePath, found]
      exact ih _ _ child inner
  | enclosed parent side body ih =>
    simp only [accepts] at success
    obtain ⟨tag, left, right, found, rfl, outer⟩ := success
    simpa only [probePath, found] using ih parent (side :: path) outer required

def selectedPair (head tail : Use Site) : Use Site :=
  .both (.field .first head) (.field .second tail)

theorem selectedPair_accepts (site left right : Site) (tag : Nat) (head tail : Use Site)
    (found : expose site = some (.pair tag left right))
    (first : head.accepts expose left) (second : tail.accepts expose right) :
    (selectedPair head tail).accepts expose site := by
  exact ⟨⟨tag, left, right, found, first⟩, ⟨tag, left, right, found, second⟩⟩

def sharedPath (direct sibling : Use Site) (path : List Side) : Bool :=
  (both direct sibling).needs path

theorem sharedPath_sound (site : Site) (direct sibling : Use Site) (path : List Side)
    (first : direct.accepts expose site) (second : sibling.accepts expose site)
    (yes : sharedPath direct sibling path) : (probePath expose site path).isSome :=
  sound expose (.both direct sibling) site path ⟨first, second⟩ yes

example : sharedPath (.inspect : Use Nat) (selectedPair .inspect .unused) [.first] = true := by decide
example : sharedPath (.inspect : Use Nat) (selectedPair .inspect .unused) [.first, .first] = false := by decide
example : sharedPath (selectedPair .unused .inspect : Use Nat) .unused [.second] = true := by decide
example : sharedPath (.inspect : Use Nat) .unused [.second] = false := by decide
example : (alternative (.inspect : Use Nat) (.field .first .inspect)).needs [.first] = false := by decide
example : (enclosed 0 .second (.field .second (.field .first .inspect))).needs [.first] = true := by decide

end Use
end Pine
