import Lean
namespace Root1519
-- Only elementary resource inequalities, not compactness or full model proof.
theorem packed_padding_exceeds (n : Nat) : n < (n+2)^2 := by
  have h : 1 ≤ n+2 := by omega
  have h₂ : n+2 ≤ (n+2)*(n+2) := by
    have := Nat.mul_le_mul_left (n+2) h
    simpa using this
  simp only [Nat.pow_succ, Nat.pow_zero, Nat.one_mul]
  omega
theorem no_bounded_decoder (N : Nat) (decodeLength : Nat → Nat)
    (h : ∀ i, decodeLength i ≤ N) :
    ¬ ∃ i, decodeLength i = (N+2)^2 := by
  rintro ⟨i, hi⟩
  have h₁ := packed_padding_exceeds N
  have h₂ := h i
  omega
theorem true_guard_excludes (ValA : Nat → Prop) (ValF : Nat → Prop)
    (B : Prop) (t : Nat → Nat)
    (omitted : ∀ u, ¬ ValA u)
    (sound : ∀ w, B → ValF w → ValA (t w))
    (guard : B) : ∀ w, ¬ ValF w := by
  intro w hw
  exact omitted (t w) (sound w guard hw)
theorem dichotomy_exclusive (ValA ValF : Nat → Prop)
    (B : Prop) (t : Nat → Nat) (omitted : ∀ u, ¬ ValA u)
    (sound : ∀ w, B → ValF w → ValA (t w)) :
    (∃ w, ValF w) → ¬ B := by
  rintro ⟨w, hw⟩ guard
  exact omitted (t w) (sound w guard hw)
end Root1519
