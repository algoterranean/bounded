import Std
namespace AnnotatedGlue2546
abbrev V (d:Nat):=Fin d→Bool
def zero {d:Nat}:V d := fun _=>false
def xor {d:Nat}(x y:V d):V d := fun i=>x i^^y i
theorem xor_zero {d:Nat}(x:V d) : xor x zero=x := by
  funext i
  cases h:x i <;> simp [xor,zero,h]

/-- Exact checked matrix action identity specialized to the zero
    mismatch state. The K map and its zero property are supplied by
    the source annotation, not arbitrary rank assumptions. -/
theorem restrictions_from_zero {p q r d:Nat}
    (left:V d→V p) (right:V d→V q)
    (glue:V p→V q→V d) (delta:V p→V q→V r)
    (kl:V r→V p) (kr:V r→V q)
    (kl0:kl zero=zero) (kr0:kr zero=zero)
    (hl:∀ a b,left (glue a b)=xor a (kl (delta a b)))
    (hr:∀ a b,right (glue a b)=xor b (kr (delta a b)))
    (a:V p) (b:V q) (h:delta a b=zero) :
    left (glue a b)=a ∧ right (glue a b)=b := by
  constructor
  · rw [hl,h,kl0,xor_zero]
  · rw [hr,h,kr0,xor_zero]

/-- Inactive leaf retains actual boundary wire assignment from the
    fixed full-tree right inverse. No clause condition is imposed. -/
theorem inactive_leaf {p q:Nat} (R:V p→V q) (Y:V q→V p)
    (rightInv:∀ s,R (Y s)=s) (s:V q) : ∃ y,R y=s :=
  ⟨Y s,rightInv s⟩

/-- Active-leaf exclusion from a checked boundary combination: every
    local falsification row is determined by the boundary state. -/
theorem active_zero {P Q:Type} (R:P→Q) (L:P→Prop) (s:Q)
    (entails:∀ y,R y=s→L y) :
    ¬∃ y,R y=s∧¬L y := by
  rintro ⟨y,hy,hn⟩
  exact hn (entails y hy)

/-- Exhaustive finite state-pair classification for a negative parent:
    if no compatible pair has both positive flags, each candidate pair
    is incompatible or has an already checked negative child flag. -/
theorem negative_pair (compat posL posR:Bool)
    (h:¬(compat=true∧posL=true∧posR=true)) :
    compat=false∨posL=false∨posR=false := by
  cases compat <;> cases posL <;> cases posR <;> simp_all

#print axioms restrictions_from_zero
#print axioms inactive_leaf
#print axioms active_zero
#print axioms negative_pair
end AnnotatedGlue2546
