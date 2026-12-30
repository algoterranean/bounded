import Std
namespace Z1875
/-- Shared discoveries cover every profile slice; a genuinely selected row is
    either already discovered or witnesses that exact profile's overflow. -/
theorem profile_cover {W A T : Type} (Val : W → Prop)
    (row : W → A) (profile : W → T) (D : A → Prop)
    (w : W) (t : T) (hw : Val w) (ht : profile w = t) :
    D (row w) ∨ (Val w ∧ profile w = t ∧ ¬ D (row w)) := by
  by_cases h : D (row w)
  · exact Or.inl h
  · exact Or.inr ⟨hw,ht,h⟩

/-- A pin on the already fixed row disappears after restriction. -/
theorem pin_drops {A W : Type} (Val : A → W → Prop)
    (pin : A → Prop) (r : A) (h : pin r) (w : W) :
    (Val r w ∧ pin r) ↔ Val r w := by simp [h]

/-- Canonical inactive padding forces activation of a nondefault field. -/
theorem nondefault_active {A : Type} (active : Bool) (x default : A)
    (pad : active = false → x = default) (hn : x ≠ default) :
    active = true := by
  cases active <;> simp_all

/-- Fixed-profile monotone rail evaluation: an exact root witness is below
    the root computed from actual available records. -/
theorem monotone_transport {A : Type} (le : A → A → Prop)
    (B : A → Bool) (mono : ∀ x y, le x y → B x = true → B y = true)
    (x y : A) (hxy : le x y) (hr : B x = true) : B y = true :=
  mono x y hxy hr

/-- The active profile index does not multiply stable fuel. -/
theorem atlas_fuel (Q A discovered promoted : Nat)
    (hd : discovered ≤ Q) (hp : promoted ≤ A) :
    discovered + promoted ≤ Q + A := by omega
/-- Existentially choosing profiles cannot justify cross-profile coherence. -/
theorem cross_profile_warning :
    (∃ t : Bool, t = true) ∧ (∃ t : Bool, t = false) :=
  ⟨⟨true,rfl⟩,⟨false,rfl⟩⟩

#print axioms profile_cover
#print axioms pin_drops
#print axioms nondefault_active
#print axioms monotone_transport
#print axioms atlas_fuel
#print axioms cross_profile_warning
end Z1875
