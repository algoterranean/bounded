import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
namespace ATG.Sharp3207
open Polynomial
open scoped BigOperators

/-- The slope counts of one nonzero scalar pair, in the q+1 projective directions. -/
theorem one_term_projective {K:Type*} [Field K] [Fintype K] [DecidableEq K] (t z:K) :
    (if t=0 then 0 else 1) +
      (Finset.univ.filter fun a:K => z-a*t≠0).card ≤ Fintype.card K := by
  by_cases ht:t=0
  · subst t
    by_cases hz:z=0 <;> simp [hz]
  · have he : (Finset.univ.filter fun a:K => z-a*t≠0) = Finset.univ.erase (z/t) := by
      ext a
      have hzero : z-a*t=0 ↔ a=z/t := by rw [sub_eq_zero,eq_div_iff ht]; exact eq_comm
      simp [hzero]
    rw [he,if_neg ht,Finset.card_erase_of_mem (Finset.mem_univ (z/t)),Finset.card_univ]
    have hp : 0<Fintype.card K := Fintype.card_pos
    omega

/-- Combining the q+1 rank bounds yields the exact defect bound. -/
theorem projective_defect (q n r s:Nat)(hn:n≤r)(h:q*n+s≤q*r): s≤q*(r-n) := by
  have h₁ : q*r=q*n+q*(r-n) := by
    rw [←Nat.mul_add,Nat.add_sub_of_le hn]
  omega

/-- The actual characteristic polynomial from the diagonal product and its derivative. -/
theorem all_field_product (K:Type*) [Field K] [Fintype K] :
    (∏ a:K, (X - C a)) = (X^(Fintype.card K)-X : K[X]) := by
  classical
  have h := FiniteField.roots_X_pow_card_sub_X K
  have hQ : 1 < Fintype.card K := Fintype.one_lt_card
  have hd := FiniteField.X_pow_card_sub_X_natDegree_eq K hQ
  have hm : (X^(Fintype.card K)-X : K[X]).Monic := by
    apply Monic.sub_of_left
    · exact monic_X_pow _
    · rw [degree_X,degree_X_pow]; norm_cast
  have hr : Multiset.card (X^(Fintype.card K)-X : K[X]).roots =
      (X^(Fintype.card K)-X : K[X]).natDegree := by
    rw [h,hd]
    rfl
  rw [← (prod_multiset_X_sub_C_of_monic_of_roots_card_eq hm hr), h]
  rfl

theorem artin_schreier_derivative (K:Type*) [Field K] [Fintype K] :
    derivative (X^(Fintype.card K)-X : K[X]) = -1 := by
  rw [derivative_sub,derivative_X,derivative_X_pow,FiniteField.cast_card_eq_zero K,C_0,
    zero_mul,zero_sub]

theorem growing_exact_budget (q c:Nat)(hq:0<q)(hc:0<c):
    q*(q*c+c)=q*(q*c)+q*c ∧ 0<q*c := by
  constructor
  · rw [Nat.mul_add]
  · exact Nat.mul_pos hq hc

#print axioms one_term_projective
#print axioms projective_defect
#print axioms all_field_product
#print axioms artin_schreier_derivative
#print axioms growing_exact_budget
end ATG.Sharp3207
