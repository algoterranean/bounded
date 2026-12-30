import Std

namespace Cutoff

/-- Uniform resource inequality: a binary scale of size 2^m costs only
    (m+2) additional exponent units per factor of the local clock base. -/
theorem scale_le_clock (m b : Nat) (hb : 2 ≤ b) :
    2 ^ m + 2 ≤ b ^ (m + 2) := by
  have h1 : 1 ≤ 2 ^ m := Nat.one_le_pow _ _ (by decide)
  have h2 : 2 ^ m + 2 ≤ 2 ^ (m + 2) := by
    rw [Nat.pow_add]
    omega
  exact Nat.le_trans h2 (Nat.pow_le_pow_left hb _)

/-- Product of fixed scale and input-size polynomial fits the local clock. -/
theorem product_clock (m b k : Nat) (hb : 2 ≤ b) :
    (2 ^ m + 2) ^ k * b ^ k ≤ b ^ ((m + 2) * k + k) := by
  have h := Nat.pow_le_pow_left (scale_le_clock m b hb) k
  calc
    (2 ^ m + 2) ^ k * b ^ k ≤ (b ^ (m + 2)) ^ k * b ^ k :=
      Nat.mul_le_mul_right _ h
    _ = b ^ ((m + 2) * k + k) := by
      rw [← Nat.pow_mul, ← Nat.pow_add]

/-- Multiplicative fixed-budget overhead can be absorbed by extra exponent. -/
theorem clock_with_constant (m b k j C : Nat) (hb : 2 ≤ b)
    (hC : C ≤ 2 ^ j) :
    C * ((2^m + 2)^k * b^k) ≤ b^(j + ((m+2)*k+k)) := by
  have hC' : C ≤ b ^ j := Nat.le_trans hC (Nat.pow_le_pow_left hb _)
  calc
    C * ((2^m+2)^k*b^k) ≤ b^j * b^((m+2)*k+k) :=
      Nat.mul_le_mul hC' (product_clock m b k hb)
    _ = b^(j+((m+2)*k+k)) := by rw [← Nat.pow_add]

/-- Abstract universal finite witness search.  The list contains outputs
    of the explicitly bounded simulations; its verifier is the SAT checker.
    This lemma does not implement the simulator or the native encoding. -/
def firstValid? {α : Type} (check : α → Bool) : List α → Option α
  | [] => none
  | a::as => if check a then some a else firstValid? check as

theorem none_excludes {α : Type} (check : α → Bool) (xs : List α)
    (hn : firstValid? check xs = none) :
    ∀ a ∈ xs, check a = false := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    by_cases hx : check x = true
    · simp [firstValid?, hx] at hn
    · have hx' : check x = false := by cases h : check x <;> simp_all
      have hn' : firstValid? check xs = none := by
        simpa [firstValid?, hx'] using hn
      intro a ha
      simp only [List.mem_cons] at ha
      rcases ha with h|h
      · simpa [h] using hx'
      · exact ih hn' a h

theorem some_valid {α : Type} (check : α → Bool) (xs : List α) (a : α)
    (hs : firstValid? check xs = some a) :
    check a = true := by
  induction xs with
  | nil => simp [firstValid?] at hs
  | cons x xs ih =>
    by_cases hx : check x = true
    · simp [firstValid?, hx] at hs
      simpa [← hs] using hx
    · have hx' : check x = false := by cases h : check x <;> simp_all
      apply ih
      simpa [firstValid?, hx'] using hs

/-- Source-level local matrix abstraction: a truthful YES never fails; a
    failed test in a genuine total trace must be a NO with valid candidate. -/
theorem local_failure_forces_reversal (yes validOutput validCandidate : Bool)
    (sound : yes = true → validOutput = true)
    (failure : ¬ (if yes then validOutput = true else validCandidate = false)) :
    yes = false ∧ validCandidate = true := by
  cases yes <;> cases validOutput <;> cases validCandidate <;> simp_all

#print axioms scale_le_clock
#print axioms product_clock
#print axioms clock_with_constant
#print axioms none_excludes
#print axioms some_valid
#print axioms local_failure_forces_reversal

end Cutoff
