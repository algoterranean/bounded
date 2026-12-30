import Std
namespace ROOT1367

theorem finite_candidates_decide {F W : Type} (Val : F → W → Prop)
    [∀ f w, Decidable (Val f w)] (L : List (F → W))
    (cover : ∀ f, (∃ w, Val f w) → ∃ A ∈ L, Val f (A f)) (f : F) :
    L.any (fun A => decide (Val f (A f))) = true ↔ ∃ w, Val f w := by
  simp only [List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨A, _, h⟩
    exact ⟨A f, h⟩
  · exact cover f

theorem guard_cannot_hold {F W Y V : Type}
    (Val : F → W → Prop) (Inv : Y → V → Prop)
    (f : F) (y : Y) (B : Prop) (P : W → V)
    (transport : B → ∀ w, Val f w → Inv y (P w))
    (homit : ∀ v, ¬Inv y v) (w : W) (hw : Val f w) : ¬B :=
  fun hb => homit (P w) (transport hb w hw)

theorem seed_guard_gives_inverse {Seed F W Y V : Type}
    (gen : Seed → F) (Val : F → W → Prop) (Inv : Y → V → Prop)
    (wit : Seed → W) (valid : ∀ s, Val (gen s) (wit s))
    (y : Y) (guard : F → Prop) (P : F → W → V)
    (sound : ∀ f w, guard f → Val f w → Inv y (P f w))
    (s : Seed) (hit : guard (gen s)) : Inv y (P (gen s) (wit s)) :=
  sound (gen s) (wit s) hit (valid s)

theorem coverage_or_anchor {F W Y V : Type}
    (Val : F → W → Prop) (Inv : Y → V → Prop)
    (f : F) (y : Y) (w : W) (hw : Val f w)
    (earlyNo : Prop) (P : W → V)
    (onNo : earlyNo → Val f w → Inv y (P w)) :
    ¬earlyNo ∨ ∃ v, Inv y v := by
  classical
  by_cases h : earlyNo
  · exact Or.inr ⟨P w,onNo h hw⟩
  · exact Or.inl h

#print axioms finite_candidates_decide
#print axioms guard_cannot_hold
#print axioms seed_guard_gives_inverse
#print axioms coverage_or_anchor
end ROOT1367
