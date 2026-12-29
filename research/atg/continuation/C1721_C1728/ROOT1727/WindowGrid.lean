import Std
namespace ROOT1727

theorem adjacent_padding_bound (m N prev : Nat)
    (hm : 1 ≤ m) (hp : prev < N) :
    m * prev ≤ (m + N + 2)^2 := by
  have hp' : prev ≤ m + N + 2 := by omega
  have hm' : m ≤ m + N + 2 := by omega
  simpa [Nat.pow_two] using Nat.mul_le_mul hm' hp'

theorem code_exp_cutoff (m L N q : Nat)
    (hm : m ≤ q) (hfirst : L = m ∨ ∃ prev, prev < N ∧ L = m*prev) :
    L ≤ (q+N+2)^2 := by
  rcases hfirst with hL | ⟨p,hp,hL⟩
  · rw [hL]
    have hq : q ≤ q+N+2 := by omega
    have h1 : 1 ≤ q+N+2 := by omega
    calc
      m ≤ q := hm
      _ = q*1 := by simp
      _ ≤ (q+N+2)^2 := by simpa [Nat.pow_two] using Nat.mul_le_mul hq h1
  · rw [hL]
    have hq : m ≤ q+N+2 := by omega
    have hp' : p ≤ q+N+2 := by omega
    simpa [Nat.pow_two] using Nat.mul_le_mul hq hp'

theorem high_window_advice (m t C n A : Nat)
    (hA : A ≤ m^C) (hn : m^t ≤ n) :
    A^t ≤ n^C := by
  have h₁ := Nat.pow_le_pow_left hA t
  have h₂ := Nat.pow_le_pow_left hn C
  calc
    A^t ≤ (m^C)^t := h₁
    _ = (m^t)^C := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
    _ ≤ n^C := h₂

-- A checked normalization to a good-length padded string transfers
-- verification completeness and safety without assuming correctness at
-- intermediate lengths.
theorem padding_transfer {F X Z : Type}
    (Unsat : F → Prop) (Good : X → Prop) (verify : X → Z → Prop)
    (pad : F → X) (correct : ∀ f, Good (pad f) ↔ Unsat f)
    (checker : ∀ x, Good x ↔ ∃ z, verify x z)
    (f : F) : Unsat f ↔ ∃ z, verify (pad f) z := by
  exact (correct f).symm.trans (checker (pad f))

#print axioms adjacent_padding_bound
#print axioms code_exp_cutoff
#print axioms high_window_advice
#print axioms padding_transfer
end ROOT1727
