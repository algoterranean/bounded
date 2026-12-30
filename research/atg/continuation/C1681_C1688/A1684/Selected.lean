import Std
namespace A1684
theorem selected_profile_iff (B : (Nat → Bool) → Prop) (c : Nat → Bool)
    (mono : ∀ s t, (∀ i, s i = true → t i = true) → B s → B t) :
    (∃ s, (∀ i, s i = true → c i = true) ∧ B s) ↔ B c := by
  constructor
  · rintro ⟨s, h, hs⟩
    exact mono s c h hs
  · intro hc
    exact ⟨c, fun _ hi => hi, hc⟩
theorem and_mono (a b c d : Bool) (h1 : a = true → c = true)
    (h2 : b = true → d = true) :
    (a && b) = true → (c && d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp_all
theorem relative_exclusion {F C J : Prop} (h : F → C → J) (homit : ¬ J) :
    F → ¬ C := fun hf hc => homit (h hf hc)
theorem selected_xor {F C J : Prop} (h : F → C → J) (homit : ¬J)
    (complete : ¬F → C) : (F ∨ C) ∧ ¬(F ∧ C) := by
  constructor
  · by_cases hf : F
    · exact Or.inl hf
    · exact Or.inr (complete hf)
  · rintro ⟨hf,hc⟩
    exact homit (h hf hc)
#print axioms selected_profile_iff
#print axioms and_mono
#print axioms relative_exclusion
#print axioms selected_xor
end A1684
