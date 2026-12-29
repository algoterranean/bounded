import Std
namespace D1890

-- Strict all-record interface: a passing first reply forces an actual NO and genuine witness.
theorem late_upgrade {Z W : Type} (Q : Z → W → Prop) (isNo : Z → Prop)
    (val : W → Prop) (extract : Z → W) (w0 : W)
    (localGuard : ∀ z, Q z w0 → isNo z ∧ val (extract z))
    (deterministic : ∀ z1 z2, Q z1 w0 → Q z2 (extract z1) → isNo z1 → isNo z2)
    (rejectsValid : ∀ z w, Q z w → isNo z → ¬ val w)
    (z1 z2 : Z) : ¬ (Q z1 w0 ∧ Q z2 (extract z1)) := by
  intro h
  have g := localGuard z1 h.1
  exact (rejectsValid z2 (extract z1) h.2 (deterministic z1 z2 h.1 h.2 g.1)) g.2

theorem missing_image_no_pass {X Y Z : Type} (f : X → Y) (y : Y)
    (pass : Z → Prop) (project : Z → X)
    (guard : ∀ z, pass z → f (project z) = y)
    (missing : ∀ x, f x ≠ y) (z : Z) : ¬pass z := by
  intro h
  exact missing (project z) (guard z h)

theorem recovery_inverts {X Y W : Type} (f : X → Y)
    (val : Y → W → Prop) (project : W → X)
    (guard : ∀ y w, val y w → f (project w) = y)
    (early : Y → W) (x : X) (h : val (f x) (early (f x))) :
    f (project (early (f x))) = f x := guard _ _ h

theorem splice_valid (recognized : Prop) [Decidable recognized]
    (loc glob : Prop) (h₁ : recognized → loc) (h₂ : ¬recognized → glob) :
    if recognized then loc else glob := by
  by_cases h : recognized
  · simp [h, h₁ h]
  · simp [h, h₂ h]

#print axioms late_upgrade
#print axioms missing_image_no_pass
#print axioms recovery_inverts
#print axioms splice_valid
end D1890
