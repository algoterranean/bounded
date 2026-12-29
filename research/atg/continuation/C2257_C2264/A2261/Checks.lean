import Std
namespace A2261
theorem xor_shift (r z d : Bool) : ((r ^^ d) ^^ (z ^^ d)) = (r ^^ z) := by
 cases r <;> cases z <;> cases d <;> decide
theorem project_response {K B P : Type} (V : (B → Bool) → P → Prop)
 (r z : K → B → Bool) (p : K → P) (d : B → Bool)
 (h : ∀ k, V (fun b => r k b ^^ z k b) (p k)) (k : K) :
 V (fun b => (r k b ^^ d b) ^^ (z k b ^^ d b)) (p k) := by
 have e : (fun b => (r k b ^^ d b) ^^ (z k b ^^ d b)) = (fun b => r k b ^^ z k b) := by
  funext b
  exact xor_shift (r k b) (z k b) (d b)
 rw [e]
 exact h k
theorem bank_receipt_safe {J W F : Type} (inside : J → W → Prop)
 (valid : F → W → Prop) (f : F) (decode : W → J × W)
 (safe : ∀ w, valid f w → inside (decode w).1 (decode w).2)
 (hOmit : ∀ j w, ¬ inside j w) : ¬ ∃ w, valid f w := by
 intro h
 obtain ⟨w,hw⟩ := h
 exact hOmit (decode w).1 (decode w).2 (safe w hw)
theorem bank_or_safe {J W : Type} (inside : J → W → Prop)
 (selected : J → Prop) (hOmit : ∀ j w, ¬ inside j w) :
 ¬ ∃ j w, selected j ∧ inside j w := by
 intro h
 obtain ⟨j,w,_,hw⟩ := h
 exact hOmit j w hw
theorem slot_cap (n c C : Nat) (hc : 0 < c) (h : n ≤ C/c) : n*c ≤ C :=
 (Nat.le_div_iff_mul_le hc).mp h
theorem scaled_loss (good inv tv den : Nat) (h : inv+tv+den ≤ good) : den ≤ good-inv-tv := by omega
#print axioms xor_shift
#print axioms project_response
#print axioms bank_receipt_safe
#print axioms bank_or_safe
#print axioms slot_cap
#print axioms scaled_loss
end A2261
