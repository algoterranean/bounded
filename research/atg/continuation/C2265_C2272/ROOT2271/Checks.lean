import Std
namespace ROOT2271
theorem completeness_tag {F W P : Type} (Val : F → W → Prop) (Cert : F → P → Prop) :
    (∀ f, (¬∃ w,Val f w) → ∃ p,Cert f p) ↔
    (∀ f, (∃ w,Val f w) ∨ (∃ p,Cert f p)) := by
  constructor
  · intro h f
    by_cases hs : ∃ w,Val f w
    · exact Or.inl hs
    · exact Or.inr (h f hs)
  · intro h f hn
    cases h f with
    | inl hs => exact False.elim (hn hs)
    | inr hp => exact hp
theorem union_sound {I F W P : Type} (Val : F → W → Prop) (Cert : I → F → P → Prop)
    (sound : ∀ i f p w,Cert i f p → Val f w → False) :
    ∀ f w, (∃ i p,Cert i f p) → Val f w → False := by
  intro f w h hw
  obtain ⟨i,p,hp⟩ := h
  exact sound i f p w hp hw
theorem tagged_decision {F W P : Type} (Val : F → W → Prop) (Cert : F → P → Prop)
    (choose : F → Sum W P)
    (correct : ∀ f,match choose f with
      | .inl w => Val f w
      | .inr p => Cert f p)
    (sound : ∀ f p w,Cert f p → Val f w → False) (f : F) :
    (∃ w,Val f w) ↔ (∃ w,choose f = .inl w) := by
  constructor
  · intro ⟨w,hw⟩
    cases e : choose f with
    | inl v => exact ⟨v,rfl⟩
    | inr p =>
      have hp:=correct f
      rw [e] at hp
      exact False.elim (sound f p w hp hw)
  · intro ⟨w,hw⟩
    have h:=correct f
    rw [hw] at h
    exact ⟨w,h⟩
theorem malformed_free {F O : Type} (Legal : F → Prop) (Good : F → O → Prop)
    (fallback : O) (hbad : ∀ f,¬Legal f → Good f fallback)
    (hgood : ∀ f,Legal f → ∃ o,Good f o) : ∀ f,∃ o,Good f o := by
  intro f
  by_cases h:Legal f
  · exact hgood f h
  · exact ⟨fallback,hbad f h⟩
theorem simulation_from_translator {F P Q : Type} (C1 : F → P → Prop) (C2 : F → Q → Prop)
    (t : F → P → Q) (h : ∀ f p,C1 f p → C2 f (t f p)) :
    ∀ f p,C1 f p → ∃ q,C2 f q := fun f p hp => ⟨t f p,h f p hp⟩
theorem no_total_of_gap {F W P : Type} (Val : F → W → Prop) (Cert : F → P → Prop)
    (f : F) (hV : ∀ w,¬Val f w) (hC : ∀ p,¬Cert f p) :
    ¬(∀ g,(∃ w,Val g w) ∨ ∃ p,Cert g p) := by
  intro h
  cases h f with
  | inl hv => obtain ⟨w,hw⟩:=hv;exact hV w hw
  | inr hp => obtain ⟨p,hp⟩:=hp;exact hC p hp
theorem ambient_sound_omission {W P : Type} (Val : W → Prop) (Cert : P → Prop)
    (sound : ∀ w p,Val w → Cert p → False) (w : W) (hw : Val w) :
    ∀ p,¬Cert p := fun p hp=>sound w p hw hp
#print axioms completeness_tag
#print axioms union_sound
#print axioms tagged_decision
#print axioms malformed_free
#print axioms simulation_from_translator
#print axioms no_total_of_gap
#print axioms ambient_sound_omission
end ROOT2271
