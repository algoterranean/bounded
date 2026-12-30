import Std
namespace R2873
inductive V where
  | bit : Nat→Nat→V
  | selector : Nat→Nat→Nat→Bool→V
deriving DecidableEq
abbrev Lit := V × Bool
inductive Atom where
  | bit : Nat→Nat→Bool→Atom
  | top
  | bot
deriving DecidableEq

def sub : Lit → Atom
  | (.bit i l,b) => .bit i l b
  | (.selector i _ l true,b) => .bit i l b
  | (.selector _ _ _ false,b) => if b then .bot else .top

def clean (C : List Lit) : List Atom :=
  (C.map sub).filter (· != .bot)
def selectorBlock (i j : Nat) (ls : List Nat) : List Lit :=
  ls.flatMap fun l => [(.selector i j l false,true),(.selector i j l true,true)]
def pigeon (i : Nat) (ls : List Nat) : List Atom :=
  ls.map fun l => .bit i l true
def implyLeft (i j l : Nat) (b : Bool) : List Lit :=
  [(.selector i j l b,false),(.bit i l,b)]
def implyRight (i j l : Nat) (b : Bool) : List Lit :=
  [(.selector i j l b,false),(.bit j l,!b)]

theorem selector_or_to_pigeon (i j : Nat) (ls : List Nat) :
    clean (selectorBlock i j ls)=pigeon i ls := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp [selectorBlock,clean,pigeon,sub] at ih ⊢
    exact ih

theorem selected_left_taut (i j l : Nat) :
    clean (implyLeft i j l true)=[.bit i l false,.bit i l true] := rfl
theorem selected_right_collision (i j l : Nat) :
    clean (implyRight i j l true)=[.bit i l false,.bit j l false] := rfl
theorem inactive_left_top (i j l : Nat) :
    .top ∈ clean (implyLeft i j l false)  := by simp [clean,implyLeft,implyRight,sub]
theorem inactive_right_top (i j l : Nat) :
    .top ∈ clean (implyRight i j l false)  := by simp [clean,implyLeft,implyRight,sub]

def pigeonRow (i : Nat) (ls : List Nat) : List Lit :=
  ls.map fun l => (.bit i l,true)
def atMost (i l k : Nat) : List Lit :=
  [(.bit i l,false),(.bit i k,false)]
theorem pigeon_row_fixed (i : Nat) (ls : List Nat) :
    clean (pigeonRow i ls)=pigeon i ls := by
  induction ls with
  | nil=>rfl
  | cons l ls ih => simp [pigeonRow,clean,pigeon,sub] at ih ⊢;exact ih
theorem at_most_fixed (i l k : Nat) :
    clean (atMost i l k)=[.bit i l false,.bit i k false] := rfl

#print axioms selector_or_to_pigeon
#print axioms selected_left_taut
#print axioms selected_right_collision
#print axioms inactive_left_top
#print axioms inactive_right_top
#print axioms pigeon_row_fixed
#print axioms at_most_fixed
end R2873
