import Std
namespace A1789
theorem coordinate_failure {F W C : Type}
    (Val : F → W → Prop) (Cert : F → C → Prop) (f : F)
    (hn : ∀ w, ¬ Val f w) (hc : ∀ c, ¬ Cert f c) :
    ¬ ((∃ w, Val f w) ∨ (∃ c, Cert f c)) := by
  intro h
  cases h with
  | inl h₁ =>
      obtain ⟨w,hw⟩ := h₁
      exact hn w hw
  | inr h₂ =>
      obtain ⟨c,hx⟩ := h₂
      exact hc c hx

theorem selector_detects_uncovered
    (covered valid : Bool)
    (h₁ : covered = true → valid = true)
    (h₂ : valid = true → covered = true) :
    valid = false ↔ covered = false := by
  constructor
  · intro h
    cases hc : covered
    · rfl
    · have hv := h₁ hc
      rw [h] at hv
      contradiction
  · intro h
    cases hv : valid
    · rfl
    · have hc := h₂ hv
      rw [h] at hc
      contradiction

theorem prefix_retention {K F : Type} (old new : List K)
    (Sig : K → F → Prop) (f : F)
    (h : ∃ k ∈ old, Sig k f) :
    ∃ k ∈ old ++ new, Sig k f := by
  obtain ⟨k,hk,hs⟩ := h
  exact ⟨k,List.mem_append.mpr (Or.inl hk),hs⟩

theorem selected_complete {Q F W C : Type}
    (Covered : Q → F → Prop) (Val : F → W → Prop) (Cert : Q → F → C → Prop)
    (q : Q) (f : F) (h : Covered q f)
    (selector : Covered q f → (∃ w, Val f w) ∨ ∃ c, Cert q f c)
    (negative : ∀ w, ¬ Val f w) : ∃ c, Cert q f c := by
  cases selector h with
  | inl hw =>
      obtain ⟨w,hv⟩ := hw
      exact False.elim (negative w hv)
  | inr hc => exact hc

end A1789
