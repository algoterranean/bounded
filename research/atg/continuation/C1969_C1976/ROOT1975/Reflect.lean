import Std
namespace Reflect


theorem excluded_finite_tests {A : Type}
    (P : A → Prop) (Std : A → Prop)
    (transfer : (∀ x, Std x → ¬ P x) → ∀ x, ¬ P x)
    (m : A) (hm : P m) : ∃ x, Std x ∧ P x := by
  classical
  apply Classical.byContradiction
  intro h
  have hstd : ∀ x, Std x → ¬ P x := by
    intro x hx hp
    exact h ⟨x,hx,hp⟩
  exact transfer hstd m hm

theorem full_cut_records {F W Z : Type}
    (RF : F → Prop) (RW : W → Prop) (RZ : Z → Prop)
    (Q : F → W → Z → Prop)
    (BandF : Nat → F → Prop) (BandW : Nat → W → Prop)
    (BandZ : Nat → Z → Prop)
    (fit : ∀ f w, RF f → RW w → ∃ k, BandF k f ∧ BandW k w)
    (bound : ∀ k, ∃ j, ∀ f w, BandF k f → BandW k w →
      ∃ z, BandZ j z ∧ Q f w z)
    (inside : ∀ j z, BandZ j z → RZ z) :
    ∀ f w, RF f → RW w → ∃ z, RZ z ∧ Q f w z := by
  intro f w hf hw
  obtain ⟨k,hfk,hwk⟩ := fit f w hf hw
  obtain ⟨j,hj⟩ := bound k
  obtain ⟨z,hz,hq⟩ := hj f w hfk hwk
  exact ⟨z,inside j z hz,hq⟩

theorem exact_negative {F W C : Type} (Val : F → W → Prop)
    (Neg : F → C → Prop) (Cap : F → C → Prop)
    (safe : ∀ f w c, Neg f c → ¬ Val f w)
    (cover : ∀ f, (∃ w, Val f w) ∨ ∃ c, Neg f c ∧ Cap f c) :
    ∀ f, (¬ ∃ w, Val f w) ↔ ∃ c, Neg f c ∧ Cap f c := by
  intro f
  constructor
  · intro h
    cases cover f with
    | inl hw => exact False.elim (h hw)
    | inr hc => exact hc
  · intro h hw
    obtain ⟨c,hc,_⟩ := h
    obtain ⟨w,hv⟩ := hw
    exact safe f w c hc hv

theorem local_pi3_sound {Y Z V C : Type} (R : Y → Z → V → Prop)
    (Neg : Y → Z → C → Prop)
    (sound : ∀ y z c, Neg y z c → ∀ v, R y z v)
    (accepted : ∀ y, ∃ z c, Neg y z c) :
    ∀ y, ∃ z, ∀ v, R y z v := by
  intro y
  obtain ⟨z,c,h⟩ := accepted y
  exact ⟨z,sound y z c h⟩

theorem local_pi3_complete {Y Z V C : Type} (R : Y → Z → V → Prop)
    (Neg : Y → Z → C → Prop)
    (complete : ∀ y z, (∀ v, R y z v) → ∃ c, Neg y z c)
    (truth : ∀ y, ∃ z, ∀ v, R y z v) :
    ∀ y, ∃ z c, Neg y z c := by
  intro y
  obtain ⟨z,hz⟩ := truth y
  obtain ⟨c,hc⟩ := complete y z hz
  exact ⟨z,c,hc⟩

#print axioms excluded_finite_tests
#print axioms full_cut_records
#print axioms exact_negative
#print axioms local_pi3_sound
#print axioms local_pi3_complete
end Reflect
