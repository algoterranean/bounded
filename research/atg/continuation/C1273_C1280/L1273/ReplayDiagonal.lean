import Std
namespace CycleL1273
/-- Output capacity of a fixed interpreter is at most c times its step count.
An exhausted bounded search incurs actual elapsed τ at least its cutoff T.
Even the old W alone surpasses output capacity when d≥c. -/
theorem old_clock_exceeds_capacity (c d T τ : Nat)
    (hd : c ≤ d) (hτ : T ≤ τ) :
    c*T < (d+1)*(τ+1)+1 := by
  calc
    c*T ≤ d*T := Nat.mul_le_mul_right T hd
    _ ≤ d*τ := Nat.mul_le_mul_left d hτ
    _ ≤ (d+1)*(τ+1) := Nat.mul_le_mul (by omega) (by omega)
    _ < (d+1)*(τ+1)+1 := by omega
/-- Number of binary descriptions of lengths 0...b is strictly below
number of length-ell words when b+1 < ell. -/
theorem diagonal_count (b ell : Nat) (h : b+1 < ell) :
    2^(b+1)-1 < 2^ell := by
  exact Nat.lt_of_le_of_lt (Nat.sub_le _ _) (Nat.pow_lt_pow_right (by omega) h)
/-- A proof output can fail soundness or genuine diagonal correctness,
but cannot be a true absent word that was already enumerated. -/
theorem absent_word_excludes_true_fast
    {Word : Type} (enumerated : Word → Prop) (y out : Word)
    (missing : ¬ enumerated y) (fast : enumerated out) : out ≠ y := by
  intro h
  exact missing (h ▸ fast)
#print axioms old_clock_exceeds_capacity
#print axioms diagonal_count
#print axioms absent_word_excludes_true_fast
end CycleL1273
