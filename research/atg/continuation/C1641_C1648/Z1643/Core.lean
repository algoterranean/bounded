import Std
namespace CycleZ1643
theorem correlated_no_failure {W : Type} (F K : W → Prop) (lift : W → W)
    (hlift : ∀ w, F w → K (lift w))
    (w : W) (h1 : F w) (h2 : ¬ K (lift w)) : False :=
  h2 (hlift w h1)
theorem independent_deletions {W : Type} (ok : W → Prop)
    (good bad : W) (hg : ok good) (hb : ¬ok bad) :
    (∃ w, ok w) ∧ (∃ w, ¬ok w) := ⟨⟨good,hg⟩,⟨bad,hb⟩⟩
theorem correlated_joint_refute {W : Type} (ok : W → Prop) :
    ¬ ∃ w, ok w ∧ ¬ok w := by
  intro h
  obtain ⟨w,h1,h2⟩ := h
  exact h2 h1
theorem conditional_branch_win (R H B : Prop) (hR : R → ¬H)
    (hN : ¬R → ¬B) : ¬ ((R ∧ H) ∨ (¬R ∧ B)) := by
  intro h
  cases h with
  | inl hr => exact hR hr.1 hr.2
  | inr hn => exact hN hn.1 hn.2
theorem positive_with_other {X Y A : Type} (vx : X → Prop)
    (vy : Y → Prop) (va : A → Prop) (lift : X → Y → A)
    (h : ∀ x y, vx x → vy y → va (lift x y)) (x : X) (hx : vx x)
    (y : Y) (hy : vy y) : ∃ w, va w := ⟨lift x y,h x y hx hy⟩
#print axioms correlated_no_failure
#print axioms independent_deletions
#print axioms correlated_joint_refute
#print axioms conditional_branch_win
#print axioms positive_with_other
end CycleZ1643
