import Std
namespace G2004
theorem rowShape (q n t : Nat) :
    (q+2)+(n+2)+5*(t+1)+10*(t+1) = q+2+n+2+15*(t+1) := by omega
theorem clockLength (d t : Nat) :
    (d+1)*(t+1)+1 = d*(t+1)+(t+1)+1 := by
  rw [Nat.add_mul, Nat.one_mul]
theorem capFixed (b t : Nat) (hb : 1 ≤ b) : min t (b*t) = t := by
  have h : t ≤ b*t := by
    simpa using Nat.mul_le_mul_right t hb
  exact Nat.min_eq_left h
theorem badFirstTerminal {A : Type} (state : A → Nat) (pre endrow : A)
    (q : Nat) (hpre : state pre < q) (hend : q ≤ state endrow) :
    pre ≠ endrow := by intro h; subst endrow; omega
theorem witnessTransport {W Z : Type} (Val : W → Prop) (ValK : Z → Prop)
    (A : W → Z) (P : Z → W) (fwd : ∀ w, Val w → ValK (A w))
    (back : ∀ z, ValK z → Val (P z)) (w : W) (z : Z)
    (negative : ¬ ValK (A w)) (positive : ValK z) :
    (¬ Val w) ∧ Val (P z) := ⟨fun h => negative (fwd w h),back z positive⟩
#print axioms rowShape
#print axioms clockLength
#print axioms capFixed
#print axioms badFirstTerminal
#print axioms witnessTransport
end G2004
