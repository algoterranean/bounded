import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
namespace RootColor3012

-- No primality or factorization premise at all.
theorem root_factor {N x : Nat} (hN : 2 < N) (hx : 1 ≤ x)
    (hb : x < N) (h1 : x ≠ 1) (h2 : x ≠ N-1)
    (hd : N ∣ x*x-1) :
    1 < Nat.gcd (x-1) N ∧ Nat.gcd (x-1) N < N := by
  have hp : 0 < N := by omega
  have hx' : 0 < x-1 := by omega
  have hg : 0 < Nat.gcd (x-1) N := Nat.gcd_pos_of_pos_right _ hp
  have hle := Nat.le_of_dvd hx' (Nat.gcd_dvd_left (x-1) N)
  refine ⟨?_, by omega⟩
  by_cases h : Nat.gcd (x-1) N = 1
  · have he : (x-1)*(x+1) = x*x-1 := by
      have h' := Nat.sub_add_cancel hx
      have h3 : 1 ≤ x*x := Nat.mul_pos (by omega) (by omega)
      have h4 := Nat.sub_add_cancel h3
      nlinarith
    rw [← he] at hd
    have hc : Nat.Coprime N (x-1) := by
      unfold Nat.Coprime
      rw [Nat.gcd_comm]
      exact h
    have hn : N ∣ x+1 := hc.dvd_of_dvd_mul_left hd
    have hn' := Nat.le_of_dvd (Nat.succ_pos x) hn
    omega
  · omega

#print axioms root_factor
end RootColor3012
