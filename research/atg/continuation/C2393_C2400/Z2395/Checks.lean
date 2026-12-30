import Std
namespace Z2395
def andCNF (a b y : Bool) := (!y || a) && (!y || b) && (!a || !b || y)
def notCNF (a y : Bool) := (a || y) && (!a || !y)
theorem andExact (a b y : Bool) : andCNF a b y = (y == (a && b)) := by
  cases a <;> cases b <;> cases y <;> rfl
theorem notExact (a y : Bool) : notCNF a y = (y == !a) := by
  cases a <;> cases y <;> rfl
def forbid (a b y a' b' y' : Bool) := (a != a') || (b != b') || (y != y')
theorem forbidExact (a b y a' b' y' : Bool) :
    forbid a b y a' b' y' = !( (a == a') && (b == b') && (y == y')) := by
  cases a <;> cases b <;> cases y <;> cases a' <;> cases b' <;> cases y' <;> rfl
theorem prefixProjection (a w : List Bool) :
    (w++a).take w.length=w := by simp
theorem validChallenge (R V : Bool) (h : R=true → V=true) (hn : V=false) : R=false := by
  cases hr : R
  · rfl
  · rw [h hr] at hn; contradiction
theorem boundExpansion (n g l : Nat) (h : l≤3*g) : n+l≤n+3*g := by omega
theorem standardPositive (R : Nat→Nat→Prop) (dec : Nat→Bool)
    (sound : ∀ x, dec x=true→∃ w,R x w)
    (complete : ∀ x w,R x w→dec x=true) :
    ∀ x, dec x=true ↔ ∃ w,R x w := by
  intro x; constructor
  · exact sound x
  · intro h; obtain ⟨w,hw⟩ := h; exact complete x w hw
#print axioms andExact
#print axioms notExact
#print axioms forbidExact
#print axioms prefixProjection
#print axioms validChallenge
#print axioms boundExpansion
#print axioms standardPositive
end Z2395
