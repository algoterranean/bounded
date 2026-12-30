import Std

theorem roster_safe {K W : Type} (listed : K → Prop) (valid : K → W → Prop)
    (safe : ∀ a, listed a → ∀ w, ¬ valid a w) :
    ∀ a w, valid a w → ¬ listed a := by
  intro a w h h'
  exact safe a h' w h

theorem no_hard_of_answer {K W : Type} (listed : K → Prop) (valid : K → W → Prop)
    (a : K) (reply : listed a ∨ ∃ w, valid a w) :
    ¬ (¬listed a ∧ ∀ w, ¬valid a w) := by
  intro ⟨h₁,h₂⟩
  cases reply with
  | inl h => exact h₁ h
  | inr h =>
    obtain ⟨w,hw⟩ := h
    exact h₂ w hw

theorem stable_old_path {K V : Type} (old new : K → V) (keys : K → Prop)
    (stable : ∀ k, keys k → old k = new k) (k : K) (hk : keys k) :
    old k = new k := stable k hk

#print axioms roster_safe
#print axioms no_hard_of_answer
#print axioms stable_old_path
