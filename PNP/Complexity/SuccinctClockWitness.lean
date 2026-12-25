import PNP.Complexity.OracleSeparation

/-! The numerical obstruction behind the proposed constructive SAT sentence.
The clock exponent is supplied in binary, while a witness is an actual input.
These lemmas concern lengths and running times only: they do not define
IS^1_2, prove its witnessing theorem, or formalize SAT in that theory.
See `doc/plan/intuitionistic_independence.md` for the metamathematical argument.
-/
namespace PNP.Complexity.SuccinctClockWitness

/-- Output length is polynomial in the binary length of the exponent.
`log2 k + 2` accommodates zero and fixed additive input overhead. -/
def PolynomialLengthBound {α : Type} (size : α → Nat) (f : Nat → α) : Prop :=
  ∃ C d : Nat, ∀ k, size (f k) + 1 ≤ C * (Nat.log2 k + 2) ^ d

/-- A polynomial-length output cannot always exceed a linear fraction of
the numeric exponent. Powers of two suffice to obtain the contradiction. -/
theorem exists_clock_covering_output {α : Type} (size : α → Nat) (f : Nat → α)
    (a : Nat) (bound : PolynomialLengthBound size f) :
    ∃ k, a * (size (f k) + 1) < k := by
  obtain ⟨C, d, hbound⟩ := bound
  obtain ⟨N, hN⟩ := Oracle.coef_pow_lt_two_pow d (a * C * 2 ^ d)
  refine ⟨2 ^ N, ?_⟩
  have hb : size (f (2 ^ N)) + 1 ≤ C * (N + 2) ^ d := by
    simpa only [Nat.log2_two_pow] using hbound (2 ^ N)
  calc
    a * (size (f (2 ^ N)) + 1) ≤ a * (C * (N + 2) ^ d) :=
      Nat.mul_le_mul_left a hb
    _ = (a * C) * (N + 2) ^ d := by rw [Nat.mul_assoc]
    _ ≤ (a * C) * (2 * (N + 1)) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) d)
    _ = (a * C * 2 ^ d) * (N + 1) ^ d := by
      simp only [Nat.mul_pow, Nat.mul_assoc]
    _ < 2 ^ N := hN N (Nat.le_refl N)

/-- An exponential-time solver fits the polynomial clock on inputs whose
length is small relative to the numeric clock exponent. -/
theorem exponential_time_fits_clock (a n k time : Nat)
    (runtime : time ≤ 2 ^ (a * (n + 1))) (short : a * (n + 1) ≤ k) :
    time ≤ (n + 2) ^ k := by
  exact Nat.le_trans runtime (Nat.le_trans
    (Nat.pow_le_pow_right (by omega) short)
    (Nat.pow_le_pow_left (by omega) k))

/-- A polynomial-length selector cannot refute every clock if all short
inputs are correct. The short-input hypothesis is explicit, not an axiom
about any object theory or a hidden SAT correctness assumption. -/
theorem not_refutes_every_clock {α : Type} (size : α → Nat) (f : Nat → α)
    (a : Nat) (failure : Nat → α → Prop)
    (bound : PolynomialLengthBound size f)
    (shortCorrect : ∀ k x, a * (size x + 1) ≤ k → ¬ failure k x) :
    ¬ (∀ k, failure k (f k)) := by
  obtain ⟨k, hk⟩ := exists_clock_covering_output size f a bound
  intro refutes
  exact shortCorrect k (f k) (Nat.le_of_lt hk) (refutes k)

/-- In particular, polynomial-length outputs cannot always make a fixed
exponential-time solver exceed the succinctly specified clock. -/
theorem not_always_times_out {α : Type} (size time : α → Nat) (f : Nat → α)
    (a : Nat) (runtime : ∀ x, time x ≤ 2 ^ (a * (size x + 1)))
    (bound : PolynomialLengthBound size f) :
    ¬ (∀ k, (size (f k) + 2) ^ k < time (f k)) := by
  apply not_refutes_every_clock size f a (fun k x => (size x + 2) ^ k < time x) bound
  intro k x short
  exact Nat.not_lt_of_ge
    (exponential_time_fits_clock a (size x) k (time x) (runtime x) short)

end PNP.Complexity.SuccinctClockWitness
