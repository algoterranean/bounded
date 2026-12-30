import Std
namespace ATG.PaperII.Factory1553
/-- A selected native sign known under the conditional mask fixes the branch;
unverified other-arm code needs no witness-support theorem. -/
theorem branch_prune {P Q : Prop} (b g : Bool) (h : b=g) (safe : P) :
    (if b == g then P else Q) := by rw [h]; simp [safe]

theorem conditional_yes {W V : Type} (X : W → Prop) (F : V → Prop)
    (lift : ∀ w, X w → ∃ v,F v) (hx : ∃ w,X w) :
    ∃ v,F v := by
  obtain ⟨w,hw⟩ := hx
  exact lift w hw

theorem conditional_no {W V : Type} (X : W → Prop) (F : V → Prop)
    (project : ∀ v, F v → ∃ w,X w) (hx : ¬ ∃ w,X w) :
    ¬ ∃ v,F v := by
  intro h; obtain ⟨v,hv⟩ := h
  exact hx (project v hv)

theorem forbidden_mask {M Pass : Prop} (sound : M → Pass) (collapse : ¬ Pass) :
    ¬ M := fun m => collapse (sound m)

#print axioms branch_prune
#print axioms conditional_yes
#print axioms conditional_no
#print axioms forbidden_mask
end ATG.PaperII.Factory1553
