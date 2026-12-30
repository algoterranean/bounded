import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FinCases
open scoped BigOperators
namespace TernaryCube2647

theorem indicator (x : ZMod 3) :
    1 - x^2 = if x = 0 then 1 else 0 := by
  fin_cases x <;> decide

theorem low_power_sum (e : Nat) (he : e < 2) :
    ∑ a : Fin 3, ((a.val : Nat) : ZMod 3)^e = 0 := by
  have h : e = 0 ∨ e = 1 := by omega
  rcases h with rfl|rfl <;> decide

theorem low_coordinate (n : Nat) (es : Fin n → Nat)
    (hd : (∑ i, es i) < 2*n) : ∃ i, es i < 2 := by
  by_contra H
  push_neg at H
  have hh : (∑ _i : Fin n, (2 : Nat)) ≤ ∑ i, es i :=
    Finset.sum_le_sum (fun i _ => H i)
  simp at hh
  omega

theorem monomial_cube (n : Nat) (es : Fin n → Nat)
    (hd : (∑ i, es i) < 2*n) :
    ∑ a : Fin n → Fin 3, ∏ i, ((a i).val : ZMod 3)^(es i) = 0 := by
  have hh := Fintype.prod_sum (fun (i : Fin n) (a : Fin 3) => ((a.val : Nat) : ZMod 3)^(es i))
  rw [← hh]
  obtain ⟨i,hi⟩ := low_coordinate n es hd
  exact Finset.prod_eq_zero (Finset.mem_univ i) (low_power_sum (es i) hi)

theorem polynomial_cube (n : Nat) (terms : Finset (Fin n → Nat))
    (coeff : (Fin n → Nat) → ZMod 3)
    (hd : ∀ e ∈ terms, (∑ i, e i) < 2*n) :
    ∑ a : Fin n → Fin 3, ∑ e ∈ terms,
      coeff e * ∏ i, ((a i).val : ZMod 3)^(e i) = 0 := by
  rw [Finset.sum_comm]
  apply Finset.sum_eq_zero
  intro e he
  rw [← Finset.mul_sum, monomial_cube n e (hd e he), mul_zero]

#print axioms indicator
#print axioms low_power_sum
#print axioms low_coordinate
#print axioms monomial_cube
#print axioms polynomial_cube
end TernaryCube2647
