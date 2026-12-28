import Lean
namespace Root1567
theorem candidate_no {W I : Type} (val : W → Prop) (cand : I → W)
    (complete : (∃ w, val w) → ∃ j, val (cand j))
    (all_fail : ∀ j, ¬ val (cand j)) : ∀ w, ¬ val w := by
  intro w h
  rcases complete ⟨w,h⟩ with ⟨j,hj⟩
  exact all_fail j hj

theorem candidate_yes {W I : Type} (val : W → Prop) (cand : I → W)
    (j : I) (h : val (cand j)) : ∃ w, val w := ⟨cand j,h⟩

theorem clock_product (overhead enum budget₁ budget₂ d : Nat)
    (h₁ : overhead ≤ budget₁) (h₂ : enum ≤ budget₂)
    (h₃ : budget₁ * budget₂ ≤ d) : overhead * enum ≤ d :=
  Nat.le_trans (Nat.mul_le_mul h₁ h₂) h₃

theorem cond_search {W I : Type} (ante : Prop) (val : W → Prop) (cand : I → W)
    (complete : ante → ((∃ w, val w) → ∃ j, val (cand j)))
    (h : ante) : ((∃ j, val (cand j)) ↔ ∃ w, val w) :=
  ⟨fun ⟨j,hj⟩ => ⟨cand j,hj⟩, complete h⟩
#print axioms candidate_no
#print axioms candidate_yes
#print axioms clock_product
#print axioms cond_search
end Root1567
