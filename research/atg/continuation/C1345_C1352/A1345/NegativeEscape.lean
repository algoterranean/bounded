import Std

-- Abstract finite/relational core: actual native packing, T_iter growth,
-- compactness and payload compilation are external mathematics.
theorem elementary_record_obstruction
    {R : Type} (honest : R → Prop) (old : R → Prop)
    (oldMissing : ¬ ∃ z, old z ∧ honest z)
    (reflects : (∃ z, honest z) → ∃ z, old z ∧ honest z) :
    ¬ ∃ z, honest z := by
  intro h
  exact oldMissing (reflects h)

theorem bounded_record_escape
    {R : Type} (len : R → Nat) (honest old : R → Prop)
    (oldBound : Nat → Prop)
    (oldMissing : ¬ ∃ z, old z ∧ honest z)
    (sim : ∀ z b, honest z → oldBound b → len z ≤ b → ∃ w, old w ∧ honest w)
    {z : R} (hz : honest z) {b : Nat} (hb : oldBound b) : b < len z := by
  apply Nat.lt_of_not_ge
  intro hs
  exact oldMissing (sim z b hz hb hs)

theorem hard_covered_negative_ambient
    {W R : Type} (valid : W → Prop) (yes honest : R → Prop)
    (samePolarity : ∀ z z', honest z → honest z' → (yes z ↔ yes z'))
    (correct : ∀ w, valid w → ∃ z, honest z ∧ yes z)
    {z : R} (hz : honest z) (hno : ¬ yes z) : ¬ ∃ w, valid w := by
  rintro ⟨w,hw⟩
  obtain ⟨z',hR,hY⟩ := correct w hw
  exact hno ((samePolarity z z' hz hR).mpr hY)

theorem uncovered_by_bounded_images
    {F X : Type} (g : X → F) (len : X → Nat)
    (old : X → Prop) (bound : Nat → Prop) (bad : F)
    (bounded : ∀ x, old x → ∃ b, bound b ∧ len x ≤ b)
    (excluded : ∀ x b, bound b → len x ≤ b → g x ≠ bad) :
    ¬ ∃ x, old x ∧ g x = bad := by
  rintro ⟨x,hx,he⟩
  obtain ⟨b,hb,hl⟩ := bounded x hx
  exact excluded x b hb hl he

#print axioms elementary_record_obstruction
#print axioms bounded_record_escape
#print axioms hard_covered_negative_ambient
#print axioms uncovered_by_bounded_images
