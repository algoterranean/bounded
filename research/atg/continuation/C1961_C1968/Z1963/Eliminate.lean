import Std
namespace Z1963

/-- Exact boundary overlap: retaining I and nothing outside the
    complement gives precisely the old cut intersection. -/
theorem retained_overlap {A : Type} (U O R I : A → Prop)
    (hI : ∀ x, I x ↔ U x ∧ O x)
    (includeI : ∀ x, I x → R x)
    (insideO : ∀ x, R x → O x)
    (x : A) : (U x ∧ R x) ↔ I x := by
  constructor
  · intro h
    exact (hI x).mpr ⟨h.1,insideO x h.2⟩
  · intro h
    exact ⟨((hI x).mp h).1,includeI x h⟩

/-- Exact profile table projection: every genuine local witness
    has a genuinely feasible interface. -/
theorem profile_projection {W I : Type} (Val : W → Prop)
    (profile : W → I) (Allowed : I → Prop)
    (sound : ∀ w, Val w → Allowed (profile w))
    (w : W) (hw : Val w) : Allowed (profile w) := sound w hw

/-- Exact stored representative for a permitted interface, without a
    search on the residual hard core. -/
theorem profile_lift {W I : Type} (Val : W → Prop)
    (profile : W → I) (Allowed : I → Prop) (rep : I → W)
    (checked : ∀ i, Allowed i → Val (rep i) ∧ profile (rep i) = i)
    (i : I) (hi : Allowed i) :
    ∃ w, Val w ∧ profile w = i := ⟨rep i,checked i hi⟩

/-- Genuine forward witness lift preserves the NO challenge condition
    when the normalized target history is pulled back to the old core. -/
theorem pullback_no {A B : Type} (ValA : A → Prop) (ValB : B → Prop)
    (lift : A → B) (forward : ∀ w, ValA w → ValB (lift w))
    (w : A) (h : ¬ ValB (lift w)) : ¬ ValA w := by
  intro v
  exact h (forward w v)

/-- Genuine inverse witness transport gives the old YES candidate. -/
theorem pullback_yes {A B : Type} (ValA : A → Prop) (ValB : B → Prop)
    (project : B → A) (back : ∀ w, ValB w → ValA (project w))
    (w : B) (h : ValB w) : ValA (project w) := back w h

#print axioms retained_overlap
#print axioms profile_projection
#print axioms profile_lift
#print axioms pullback_no
#print axioms pullback_yes
end Z1963
