import Std
namespace ATG.PaperII.SelfFold1577
/-- Terminal polarity supplied by winning source and true physical totality. -/
theorem terminal_guard (Sat valid yes : Prop)
    (noPass : ¬ ((yes ∧ Sat) ∨ (¬yes ∧ ¬valid))) (h : ¬valid) : ¬Sat := by
  intro sat
  by_cases y : yes
  · exact noPass (Or.inl ⟨y,sat⟩)
  · exact noPass (Or.inr ⟨y,h⟩)

/-- Absolute safe NO replies and genuine YES assignment remain legitimate
at every repeated raw key, regardless of newly submitted challenge. -/
theorem repeated_key (yes : Bool) (Sat valid : Prop)
    (soundNo : yes=false → ¬Sat) (oldYes : yes=true → Sat)
    (challenge : valid → Sat) :
    (yes=true ∧ Sat) ∨ (yes=false ∧ ¬valid) := by
  cases h : yes
  · exact Or.inr ⟨rfl,fun v=>soundNo h (challenge v)⟩
  · exact Or.inl ⟨rfl,oldYes h⟩

/-- Finite recursion only invokes smaller first occurrence indices. -/
theorem rank_decreases {j i : Nat} (earlier : j < i) : j+1 ≤ i :=
  earlier

/-- At first new terminal, invalid challenge selects NO and a valid
challenge can itself supply the YES assignment. -/
theorem terminal_pass (valid : Prop) [Decidable valid] :
    (if valid then valid else ¬valid) := by
  by_cases h : valid <;> simp [h]

/-- Provider gap is not an actual negative fact without completeness. -/
theorem provider_gap (Sat Found : Prop) (complete : Sat → Found)
    (missing : ¬Found) : ¬Sat := fun s=>missing (complete s)

#print axioms repeated_key
#print axioms terminal_pass
#print axioms provider_gap
end ATG.PaperII.SelfFold1577
