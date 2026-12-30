import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Data.Fintype.Pi
open scoped BigOperators
namespace ATG.Weighted2622
open MvPolynomial

noncomputable section
def exp {n : Nat} (a : Fin n → Bool) : Fin n →₀ Nat :=
  Finsupp.equivFunOnFinite.symm (fun i=>if a i then 1 else 0)

theorem exp_injective (n : Nat) : Function.Injective (@exp n) := by
  intro a b h
  funext i
  have hi := congrArg (fun u : Fin n →₀ Nat => u i) h
  change (if a i then 1 else 0 : Nat)=(if b i then 1 else 0) at hi
  cases ha:a i <;> cases hb:b i <;> simp_all

def witnessPoly (F : Type) [CommSemiring F] {n : Nat}
    (valid : (Fin n → Bool) → Bool) : MvPolynomial (Fin n) F :=
  ∑ a, monomial (exp a) (if valid a then 1 else 0)

theorem coeff_exact (F : Type) [CommSemiring F] {n : Nat}
    (valid : (Fin n → Bool) → Bool) (a : Fin n → Bool) :
    coeff (exp a) (witnessPoly F valid) = if valid a then 1 else 0 := by
  classical
  unfold witnessPoly
  rw [coeff_sum]
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [show exp b ≠ exp a from fun h=>hb (exp_injective n h)]
  · simp

theorem witnessPoly_ne_zero (F : Type) [CommSemiring F] [Nontrivial F] {n : Nat}
    (valid : (Fin n → Bool) → Bool) (a : Fin n → Bool) (h : valid a=true) :
    witnessPoly F valid ≠ 0 := by
  intro he
  have hc:=coeff_exact F valid a
  rw [he,h,coeff_zero] at hc
  simpa using hc

theorem eval_weight (F : Type) [CommSemiring F] {n : Nat}
    (valid : (Fin n → Bool) → Bool) (z : Fin n → F) :
    eval z (witnessPoly F valid) =
      ∑ a, (if valid a then ∏ i, (if a i then z i else 1) else 0) := by
  classical
  unfold witnessPoly
  rw [eval_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [eval_monomial,Finsupp.prod_fintype]
  · have hp : (∏ i, z i ^ exp a i) = ∏ i, (if a i then z i else 1) := by
      apply Finset.prod_congr rfl
      intro i _
      change z i ^ (if a i then 1 else 0) = if a i then z i else 1
      cases h:a i <;> simp [h]
    rw [hp]
    cases h:valid a <;> simp [h]
  · intro i
    simp

theorem degree_budget (F : Type) [CommSemiring F] {n : Nat}
    (valid : (Fin n → Bool) → Bool) : (witnessPoly F valid).totalDegree ≤ n := by
  classical
  unfold witnessPoly
  refine (totalDegree_finset_sum _ _).trans ?_
  apply Finset.sup_le
  intro a _
  apply (totalDegree_monomial_le _ _).trans
  rw [Finsupp.sum_fintype]
  · calc
      (∑ i : Fin n, exp a i) ≤ ∑ _i : Fin n, 1 := by
        apply Finset.sum_le_sum
        intro i _
        change (if a i then 1 else 0 : Nat) ≤ 1
        cases a i <;> simp
      _ = n := by simp
  · simp

#print axioms exp_injective
#print axioms coeff_exact
#print axioms witnessPoly_ne_zero
#print axioms eval_weight
#print axioms degree_budget
end
end ATG.Weighted2622
