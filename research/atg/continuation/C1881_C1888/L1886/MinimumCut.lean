import Std
namespace L1886

/-- Any witness to an old positive index below the chosen index contradicts a certified minimum. -/
theorem min_below_old {I : Type} (lt : I → I → Prop)
    (OldPos : I → Prop) (chosen : I)
    (certified : ∀ i, OldPos i → ¬ lt i chosen) :
    ∀ i, OldPos i → ¬ lt i chosen := certified

/-- If old positive witnesses have predecessor witnesses, no old positive index can be a minimum. -/
theorem no_old_min {I : Type} (lt : I → I → Prop)
    (OldPos : I → Prop) (chosen : I)
    (pred : ∀ i, OldPos i → ∃ j, OldPos j ∧ lt j i)
    (cert : ∀ i, OldPos i → ¬ lt i chosen) :
    ¬ OldPos chosen := by
  intro hp
  rcases pred chosen hp with ⟨j,hj,hl⟩
  exact cert j hj hl

/-- A positive new index must be outside the old protected-negative and old positive parts. -/
theorem requires_new {I : Type} (Old Neg Pos : I → Prop) (chosen : I)
    (partition : ∀ i, Old i → Neg i ∨ Pos i)
    (safe : ¬ Neg chosen) (nomin : ¬ Pos chosen) :
    ¬ Old chosen := by
  intro h
  cases partition chosen h with
  | inl hn => exact safe hn
  | inr hp => exact nomin hp

/-- A known fallback is certified minimal whenever every smaller actual witness
    projects to an independently protected omission. -/
theorem fallback_min {W I A : Type} (Val : W → Prop) (lt : W → W → Prop)
    (Omitted : I → Prop) (Atom : I → A → Prop)
    (w : W) (project : W → I × A)
    (safe : ∀ i a, Omitted i → ¬ Atom i a)
    (lower : ∀ z, Val z → lt z w →
      Omitted (project z).1 ∧ Atom (project z).1 (project z).2) :
    ∀ z, Val z → ¬ lt z w := by
  intro z hz hl
  have h := lower z hz hl
  exact safe _ _ h.1 h.2

/-- Actual comparator projection does not become positive in a safe extension. -/
theorem comparator_negative {W Z : Type} (Val : W → Prop) (LessVal : Z → Prop)
    (lt : W → W → Prop) (w : W) (proj : Z → W)
    (codec : ∀ z, LessVal z → Val (proj z) ∧ lt (proj z) w)
    (min : ∀ x, Val x → ¬ lt x w) :
    ∀ z, ¬ LessVal z := by
  intro z hz
  have h := codec z hz
  exact min _ h.1 h.2

#print axioms min_below_old
#print axioms no_old_min
#print axioms requires_new
#print axioms fallback_min
#print axioms comparator_negative
end L1886
