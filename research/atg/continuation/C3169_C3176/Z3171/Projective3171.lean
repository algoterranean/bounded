import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Tactic.Ring
namespace ATG.Projective3171
open Polynomial BigOperators
variable {K : Type*} [Field K]

/-- Evaluation at distinct finite nodes plus the highest coefficient
is injective at the exact projective-line boundary. -/
theorem projective_injective {I : Type*} [Fintype I] (v : I→K)
    (hv : Function.Injective v) (hn : 0 < Fintype.card I)
    (p q : K[X]) (hp : p.natDegree ≤ Fintype.card I)
    (hq : q.natDegree ≤ Fintype.card I)
    (he : ∀ i, p.eval (v i)=q.eval (v i))
    (hc : p.coeff (Fintype.card I)=q.coeff (Fintype.card I)) : p=q := by
  have hd : (p-q).natDegree ≤ Fintype.card I-1 := by
    apply natDegree_le_iff_coeff_eq_zero.mpr
    intro j hj
    rw [coeff_sub]
    rcases lt_trichotomy j (Fintype.card I) with h|h|h
    · omega
    · rw [h,hc,sub_self]
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hp h),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hq h),sub_self]
  apply sub_eq_zero.mp
  apply eq_zero_of_natDegree_lt_card_of_eval_eq_zero (p-q) hv
  · intro i;rw [eval_sub,he i,sub_self]
  · omega

/-- Constructing a projective-line interpolation from its actual cardinal
basis: finite nodes reproduce values, infinity reproduces the top
coefficient. The degree and evaluation premises are explicitly exposed. -/
theorem reconstruct {I : Type*} [Fintype I] [DecidableEq I] (v : I→K)
    (hv : Function.Injective v) (hn : 0 < Fintype.card I)
    (L : I→K[X]) (H : K[X])
    (hL : ∀ i, (L i).natDegree < Fintype.card I)
    (hLe : ∀ i j, (L i).eval (v j)=if i=j then 1 else 0)
    (hH : H.natDegree ≤ Fintype.card I)
    (hHe : ∀ i,H.eval (v i)=0)
    (hHc : H.coeff (Fintype.card I)=1)
    (p : K[X]) (hp : p.natDegree ≤ Fintype.card I) :
    p = (∑ i, C (p.eval (v i))*L i)+C (p.coeff (Fintype.card I))*H := by
  apply projective_injective v hv hn p _ hp
  · apply (natDegree_add_le _ _).trans
    apply max_le
    · apply natDegree_sum_le_of_forall_le
      intro i hi
      exact (natDegree_C_mul_le _ _).trans (hL i).le
    · exact (natDegree_C_mul_le _ _).trans hH
  · intro j
    rw [eval_add,eval_finset_sum,eval_mul,eval_C,hHe j,mul_zero,add_zero]
    simp [eval_mul,eval_C,hLe]
  · rw [coeff_add,coeff_C_mul,hHc,mul_one,finset_sum_coeff]
    have hz : (∑ i, (C (p.eval (v i))*L i).coeff (Fintype.card I))=0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [coeff_C_mul,coeff_eq_zero_of_natDegree_lt (hL i),mul_zero]
    rw [hz,zero_add]

/-- At infinity the product's highest coefficient is exactly the product
of the input highest coefficients, including when an input degree drops. -/
theorem bilinear_projective {I : Type*} [Fintype I] [DecidableEq I] (v : I→K)
    (hv : Function.Injective v) (r : ℕ) (hr : Fintype.card I=r+r)
    (hn : 0 < r) (L : I→K[X]) (H : K[X])
    (hL : ∀ i, (L i).natDegree < Fintype.card I)
    (hLe : ∀ i j, (L i).eval (v j)=if i=j then 1 else 0)
    (hH : H.natDegree ≤ Fintype.card I)
    (hHe : ∀ i,H.eval (v i)=0)
    (hHc : H.coeff (Fintype.card I)=1)
    (p q : K[X]) (hp : p.natDegree ≤ r) (hq : q.natDegree ≤ r) :
    p*q=(∑ i,C (p.eval (v i)*q.eval (v i))*L i)+C (p.coeff r*q.coeff r)*H := by
  have hd : (p*q).natDegree ≤ Fintype.card I := by
    rw [hr];exact (natDegree_mul_le).trans (Nat.add_le_add hp hq)
  rw [reconstruct v hv (by omega) L H hL hLe hH hHe hHc (p*q) hd]
  simp only [eval_mul,hr,coeff_mul_add_eq_of_natDegree_le hp hq]

-- Local CRT tensor transport: algebra product maps E and A inverse
-- transmit the componentwise rank factor expression back to source.
theorem crt_bilinear {A B : Type*} [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] {I : Type*} [Fintype I]
    (E : A ≃ₗ[K] B) (μ : A→A→A) (ν : B→B→B)
    (h : ∀ x y,E (μ x y)=ν (E x) (E y))
    (u v : I→B→ₗ[K] K) (w:I→B)
    (hν : ∀ x y,ν x y=∑ i,(u i x*v i y) • w i) (x y:A) :
    μ x y=∑ i,(u i (E x)*v i (E y)) • E.symm (w i) := by
  apply E.injective
  rw [h,hν,map_sum]
  simp

#print axioms projective_injective
#print axioms reconstruct
#print axioms bilinear_projective
#print axioms crt_bilinear
end ATG.Projective3171
