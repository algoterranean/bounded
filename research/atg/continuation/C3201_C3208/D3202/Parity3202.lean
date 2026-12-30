import Std
namespace ATG.Parity3202

-- A binary source bit satisfies x²+x=0.
theorem bool_guard (x : Bool) : Bool.xor (x && x) x=false := by
  cases x <;> decide

-- Added guarded Boolean constraints preserve anti-assignment trick:
-- final z=y*one is false (one=0, z=1), as is final const z=0.
theorem anti_gate (y : Bool) :
    true≠(y&&false) ∧ true≠false := by cases y <;> decide

-- 2^e mod 3 alternates 1,2. Root order3 requires exactly even e.
theorem pow_two_mod_three (e : Nat) :
    2^e % 3 = if e%2=0 then 1 else 2 := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [Nat.pow_succ,Nat.mul_mod,ih]
    by_cases h:e%2=0
    · have h' : (e+1)%2≠0 := by omega
      simp [h,h']
    · have h' : (e+1)%2=0 := by omega
      simp [h,h']

theorem order_three_divides (e : Nat) :
    3 ∣ (2^e-1) ↔ e%2=0 := by
  have hp : 0<2^e := Nat.pow_pos (by decide)
  rw [Nat.dvd_iff_mod_eq_zero]
  have h := pow_two_mod_three e
  by_cases he:e%2=0
  · simp only [he,if_true] at h
    constructor <;> intro h0 <;> omega
  · simp only [he,if_false] at h
    constructor <;> intro h0 <;> omega

-- Exact source counts including Boolean guards on all n input coordinates.
def E (P L C n : Nat) := 5+P+L+3*C+5*n
def A (P L C n : Nat) := 11+3*P+3*L+7*C+13*n
def B (P L C n : Nat) := 4+(if C+n>0 then 1 else 0)+P+L+2*C+5*n
def M (P L C n : Nat) := E P L C n + A P L C n
def D (P L C n : Nat) := 4*A P L C n + B P L C n

theorem parity_derivative_gap (P L C n : Nat) :
    D P L C n - 3*M P L C n =
      P+L+3*n+(if C+n>0 then 1 else 0) := by
  unfold D M E A B
  split <;> omega

theorem mode_order (P L C n : Nat) :
    3*M P L C n < D P L C n+1 := by
  unfold D M E A B
  split <;> omega

theorem defect_lower (P L C n : Nat) :
    2*M P L C n ≤ D P L C n - M P L C n := by
  unfold D M E A B
  split <;> omega

#print axioms bool_guard
#print axioms anti_gate
#print axioms pow_two_mod_three
#print axioms order_three_divides
#print axioms parity_derivative_gap
#print axioms mode_order
#print axioms defect_lower
end ATG.Parity3202
