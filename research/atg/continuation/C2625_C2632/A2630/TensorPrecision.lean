import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Fintype.Pi
open scoped BigOperators
namespace ATG.Cyclic2630

theorem diagonal_power_iff (p a c r:Nat) (hp:p.Prime) (hr:0<r) :
    p^(a*r) ∣ c^r ↔ p^a ∣ c := by
  by_cases hc:c=0
  · subst c
    rw [zero_pow (by omega : r≠0)]
    simp
  · rw [hp.pow_dvd_iff_le_factorization (pow_ne_zero _ hc),
        hp.pow_dvd_iff_le_factorization hc,Nat.factorization_pow]
    simp only [Finsupp.smul_apply,smul_eq_mul]
    rw [Nat.mul_comm a r]
    exact Nat.mul_le_mul_left_iff hr

/-- Exact normalized per-copy precision. Tensor coordinates of an
unsigned residue-count array cannot improve its divisibility threshold:
constant tuple coordinates give the converse. -/
theorem tensor_zero_iff {I:Type} [Fintype I] [DecidableEq I]
    (w:I→Nat) (p a r:Nat) (hp:p.Prime) (hr:0<r) :
    (∀ f:Fin r→I,p^(a*r) ∣ ∏ j,w (f j)) ↔ ∀ i,p^a ∣ w i := by
  constructor
  · intro h i
    have hh:=h (fun _=>i)
    simp only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] at hh
    exact (diagonal_power_iff p a (w i) r hp hr).mp hh
  · intro h f
    have hh:∀ j:Fin r,p^a∣w (f j):=fun j=>h _
    choose d hd using hh
    refine ⟨∏ j,d j,?_⟩
    calc
      (∏ j,w (f j)) = ∏ j,p^a*d j := by
        apply Finset.prod_congr rfl
        intro j _
        exact hd j
      _ = p^(a*r)*(∏ j,d j) := by
        rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,pow_mul]

#print axioms diagonal_power_iff
#print axioms tensor_zero_iff
end ATG.Cyclic2630
