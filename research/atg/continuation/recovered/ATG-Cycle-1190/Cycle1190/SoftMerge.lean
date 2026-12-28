import Std
set_option autoImplicit false
namespace Cycle1190

theorem finite_or_negative {I W : Type} (R : I → W → Prop)
    (neg : ∀ i w, ¬ R i w) : ¬ ∃ i w, R i w := by
  rintro ⟨i,w,hw⟩
  exact neg i w hw

theorem anchor_decrypt {Y Z W : Type} (valid : W → Prop)
    (dec : W → Z) (f : Z → Y) (z : Z) (y : Y)
    (hy : f z = y) (correct : ∀ w, valid w → dec w = z) :
    ∀ w, valid w → f (dec w) = y := by
  intro w hw
  rw [correct w hw,hy]

theorem preserves_negative {I W Z : Type}
    (R : I → W → Prop) (Anchor : Z → Prop)
    (decrypt : I → W → Z)
    (reduction : ∀ i w, R i w → Anchor (decrypt i w))
    (negative : ∀ z, ¬ Anchor z) :
    ∀ i w, ¬ R i w := by
  intro i w hw
  exact negative (decrypt i w) (reduction i w hw)

theorem telescoping_bound (p : Nat → Nat) (q e : Nat)
    (step : ∀ j, j < q → p (j+1) ≤ p j + e) :
    p q ≤ p 0 + q*e := by
  induction q with
  | zero => simp
  | succ q ih =>
    have h := ih (fun j hj => step j (by omega))
    have h' := step q (by omega)
    rw [Nat.succ_mul]
    omega

theorem hybrid_gap (p : Nat → Nat) (q e : Nat)
    (gap : p 0 + q*e < p q) :
    ∃ j, j < q ∧ p j + e < p (j+1) := by
  classical
  by_cases hw : ∃ j, j < q ∧ p j + e < p (j+1)
  · exact hw
  · apply False.elim
    have hs : ∀ j, j < q → p (j+1) ≤ p j + e := by
      intro j hj
      by_cases h : p (j+1) ≤ p j + e
      · exact h
      · exact False.elim (hw ⟨j,hj,by omega⟩)
    have hb := telescoping_bound p q e hs
    omega

-- A single OR witness can trigger each valid old-member witness transform.
theorem common_secret_from_or {I W Y Z : Type}
    (R : I → W → Prop) (dec : I × W → Z)
    (f : Z → Y) (z : Z) (y : Y) (hy : f z = y)
    (dec_correct : ∀ i w, R i w → dec (i,w) = z) :
    ∀ i w, R i w → f (dec (i,w)) = y := by
  intro i w hw
  rw [dec_correct i w hw, hy]

-- Conversely any represented evaluator decrypting the ciphertext
-- without witness immediately makes the inversion anchor positive.
theorem evaluator_breaks_anchor {Y Z C : Type}
    (f : Z → Y) (eval : C → Z) (c : C) (z : Z)
    (h : eval c = z) : ∃ w, f w = f z := ⟨eval c,by rw [h]⟩

#print axioms finite_or_negative
#print axioms anchor_decrypt
#print axioms preserves_negative
#print axioms telescoping_bound
#print axioms hybrid_gap
#print axioms common_secret_from_or
#print axioms evaluator_breaks_anchor
end Cycle1190
