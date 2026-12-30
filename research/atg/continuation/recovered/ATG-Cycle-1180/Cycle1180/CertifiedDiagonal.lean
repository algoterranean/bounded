import Std
set_option autoImplicit false
namespace Cycle1180
-- Abstract soundness and operational matching at the true native clock.
theorem no_certified_portfolio {P F W : Type}
    (accepted : P → Prop) (claimed : P → F → W → Prop)
    (valid : F → W → Prop) (succeeds : F → Prop)
    (sound : ∀ p, accepted p → ∃ f w, claimed p f w ∧ valid f w ∧ ¬ succeeds f)
    (replay : ∀ p f w, accepted p → claimed p f w → valid f w → succeeds f) :
    ∀ p, ¬ accepted p := by
  intro p hp
  obtain ⟨f,w,hc,hv,hbad⟩ := sound p hp
  exact hbad (replay p f w hp hc hv)

theorem bounded_proof_impossible {P F W : Type}
    (size : P → Nat) (B : Nat) (isProof : P → Prop)
    (claims : P → F → W → Prop) (valid : F → W → Prop)
    (succeeds : F → Prop)
    (sound : ∀ p, isProof p → ∃ f w, claims p f w ∧ valid f w ∧ ¬ succeeds f)
    (replay : ∀ p f w, size p ≤ B → isProof p → claims p f w →
      valid f w → succeeds f) :
    ∀ p, isProof p → B < size p := by
  intro p hp
  apply Nat.lt_of_not_ge
  intro hb
  obtain ⟨f,w,hc,hv,hn⟩ := sound p hp
  exact hn (replay p f w hb hp hc hv)

theorem default_failure {F W : Type} (valid : F → W → Prop)
    (success : F → Prop) (rejects : ∀ f, ¬ success f)
    (f : F) (w : W) (h : valid f w) : valid f w ∧ ¬ success f :=
  ⟨h,rejects f⟩

-- Exact horizon transfer: a smaller horizon certificate is valid in a
-- larger horizon; the reverse is not asserted.
theorem horizon_mono {E Z : Type} (R : E → Z → Prop) (len : Z → Nat)
    (e : E) (z : Z) (a b : Nat) (hab : a ≤ b)
    (h : R e z ∧ len z ≤ a) : R e z ∧ len z ≤ b :=
  ⟨h.1,Nat.le_trans h.2 hab⟩

theorem reduction_transport {X Y Z : Type}
    (S : X → Y → Prop) (R : Z → Y → Prop) (f : X → Z)
    (red : ∀ x y, R (f x) y → S x y)
    (solver : ∀ z, ∃ y, R z y) : ∀ x, ∃ y, S x y := by
  intro x
  obtain ⟨y, hy⟩ := solver (f x)
  exact ⟨y,red x y hy⟩

theorem count_le (b : Nat) : 2^b ≤ 2^(b+1) := by
  exact Nat.pow_le_pow_right (by decide) (by omega)

#print axioms no_certified_portfolio
#print axioms bounded_proof_impossible
#print axioms default_failure
#print axioms horizon_mono
#print axioms reduction_transport
#print axioms count_le
end Cycle1180
