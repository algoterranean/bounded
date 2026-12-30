import Std
namespace A1893
theorem oldPositiveAbove {j i : Nat} (h : j < i) : ¬ i < j := by omega
theorem oldNegativeBelow {r j : Nat} (h : r < j) : ¬ j ≤ r := by omega
theorem uniquePivot {α : Type} (slot : α → Nat) (good : α → Prop) (j : Nat)
    (w : α) (_hw : good w) (hj : slot w = j)
    (lower : ∀ z, good z → j ≤ slot z)
    (unique : ∀ z, good z → slot z = j → z = w) :
    ∀ z, good z → z = w ∨ slot w < slot z := by
  intro z hz
  by_cases h : slot z = j
  · exact Or.inl (unique z hz h)
  · exact Or.inr (by rw [hj]; have := lower z hz; omega)
theorem comparatorNegative {α : Type} (good : α → Prop) (idx : α → Nat) (j : Nat)
    (omission : ∀ w, idx w < j → ¬ good w) :
    ¬ ∃ w, good w ∧ idx w < j := by
  rintro ⟨w,hg,hi⟩; exact omission w hi hg
theorem allowedSafety {α : Type} (signed ordinary comparator positive : α → Prop)
    (cover : ∀ a, signed a → ordinary a ∨ comparator a)
    (h₁ : ∀ a, ordinary a → ¬ positive a)
    (h₂ : ∀ a, comparator a → ¬ positive a) :
    ∀ a, signed a → ¬ positive a := by
  intro a ha
  rcases cover a ha with h | h
  · exact h₁ a h
  · exact h₂ a h
#print axioms uniquePivot
#print axioms comparatorNegative
#print axioms allowedSafety
end A1893
