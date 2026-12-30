import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
namespace GeneralRoots3011

theorem root_factor {N x : Nat} (hn : 2 < N) (hx : 1 < x)
    (hb : x < N) (hne : x ≠ N-1) (hd : N ∣ x*x-1) :
    1 < Nat.gcd (x-1) N ∧ Nat.gcd (x-1) N < N := by
  have he : (x-1)*(x+1) = x*x-1 := by
    have h₁ := Nat.sub_add_cancel (show 1 ≤ x by omega)
    have h₂ := Nat.sub_add_cancel (show 1 ≤ x*x from Nat.mul_pos (by omega) (by omega))
    nlinarith
  have hprod : N ∣ (x-1)*(x+1) := by rwa [he]
  have hpos : 0 < Nat.gcd (x-1) N := Nat.gcd_pos_of_pos_right _ (by omega)
  have hle : Nat.gcd (x-1) N ≤ N := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right _ _)
  constructor
  · by_contra h
    have hg : Nat.gcd (x-1) N = 1 := by omega
    have hc : Nat.Coprime N (x-1) := by
      unfold Nat.Coprime
      rwa [Nat.gcd_comm]
    have dd := hc.dvd_of_dvd_mul_left hprod
    have hh := Nat.le_of_dvd (Nat.succ_pos x) dd
    omega
  · apply lt_of_le_of_ne hle
    intro hh
    have dd := Nat.gcd_dvd_left (x-1) N
    rw [hh] at dd
    have ll := Nat.le_of_dvd (show 0 < x-1 by omega) dd
    omega

-- Choosing a nontrivial residue requires no hidden primality test:
-- the three explicit roots of K3 cannot all be in a 2-element set.
theorem three_not_two {a b c u v : Nat} (hab : a ≠ b) (hac : a ≠ c)
    (hbc : b ≠ c) :
    (a ≠ u ∧ a ≠ v) ∨ (b ≠ u ∧ b ≠ v) ∨ (c ≠ u ∧ c ≠ v) := by
  by_cases h₁ : a=u <;> by_cases h₂ : a=v <;> by_cases h₃ : b=u <;>
    by_cases h₄ : b=v <;> by_cases h₅ : c=u <;> by_cases h₆ : c=v <;> omega

-- Fixed proper divisor yields smaller multiplicative subproblems.
theorem split_quotient {N d : Nat} (hd : d ∣ N) (h1 : 1 < d)
    (h2 : d < N) : 1 < N/d ∧ N/d < N ∧ d*(N/d)=N := by
  have hprod := Nat.mul_div_cancel' hd
  have hpos : 0 < N/d := Nat.div_pos (by omega) (by omega)
  have hq : N/d ≠ 1 := by
    intro h
    rw [h, Nat.mul_one] at hprod
    omega
  refine ⟨by omega, ?_, hprod⟩
  exact Nat.div_lt_self (by omega) h1

theorem neg_root {N x : Nat} (hx : 1 ≤ x) (hb : x < N)
    (hd : N ∣ x*x-1) : N ∣ (N-x)*(N-x)-1 := by
  have hsum : (N-x)*(N-x)-1 + N*(2*x) = N*N + (x*x-1) := by
    have hc := Nat.sub_add_cancel (Nat.le_of_lt hb)
    have hx2 : 1 ≤ x*x := Nat.mul_pos (by omega) (by omega)
    have hn2 : 1 ≤ (N-x)*(N-x) := Nat.mul_pos (by omega) (by omega)
    have ha := Nat.sub_add_cancel hx2
    have hh := Nat.sub_add_cancel hn2
    nlinarith
  have ha : N ∣ (N-x)*(N-x)-1 + N*(2*x) := by
    rw [hsum]
    exact Nat.dvd_add (Nat.dvd_mul_right N N) hd
  exact (Nat.dvd_add_iff_left (Nat.dvd_mul_right N (2*x))).mpr ha

theorem four_distinct {N x : Nat} (ho : N%2=1) (hx : 1<x)
    (hb : x < N-1) : ([1,N-1,x,N-x] : List Nat).Nodup := by
  simp
  omega

#print axioms root_factor
#print axioms three_not_two
#print axioms split_quotient
#print axioms neg_root
#print axioms four_distinct
end GeneralRoots3011
