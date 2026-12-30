import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
namespace ATG.G2764.Poly
open Polynomial
open scoped BigOperators
noncomputable section
variable {F:Type} [Field F]
local notation "P" => Polynomial F

-- Nonzero multiplier: one sampled word is uniquely determined by the
-- other words in a putative polynomial dependency.
theorem cancellation (a x y c:P)(ha:a≠0)(hx:a*x+c=0)(hy:a*y+c=0):x=y:=by
  have h:a*x+c=a*y+c:=hx.trans hy.symm
  exact mul_left_cancel₀ ha (add_right_cancel h)

theorem relation_unique {R:Nat}(A Y Z:Fin R→P)(i:Fin R)
    (ha:A i≠0)(h:∀ j≠i,Y j=Z j)
    (hy:∑ j,A j*Y j=0)(hz:∑ j,A j*Z j=0):Y i=Z i:=by
  classical
  have hother:(∑ j∈Finset.univ.erase i,A j*Y j)=(∑ j∈Finset.univ.erase i,A j*Z j):=by
    apply Finset.sum_congr rfl
    intro j hj;rw [h j (Finset.ne_of_mem_erase hj)]
  have hys:=Finset.sum_erase_add Finset.univ (fun j=>A j*Y j) (Finset.mem_univ i)
  have hzs:=Finset.sum_erase_add Finset.univ (fun j=>A j*Z j) (Finset.mem_univ i)
  rw [hy] at hys;rw [hz] at hzs
  exact cancellation _ _ _ _ ha (by rw [add_comm];exact hys) (by rw [add_comm,hother];exact hzs)

def fromWord {d:Nat}(y:Fin d→F):P:=∑ j,monomial j.val (y j)

-- Toeplitz evaluation matrix rows are literal coefficient vectors of
-- shifted Y polynomials. Arbitrary row weights correspond to A_j*Y_j.
def rowComb {R m:Nat}(a:Fin R→Fin m→F)(Y:Fin R→P):P:=
  ∑ j,∑ i,C (a j i)*(X^i.val*Y j)

theorem row_comb_eq {R m:Nat}(a:Fin R→Fin m→F)(Y:Fin R→P):
    rowComb a Y=∑ j,fromWord (a j)*Y j:=by
  unfold rowComb fromWord
  congr 1;funext j
  rw [Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i hi
  rw [←C_mul_X_pow_eq_monomial,mul_assoc]

-- Matrix linear dependence (all coefficient coordinates vanish) is exactly
-- a polynomial relation. Finite coefficient support is d+m−1 externally.
theorem dependence_poly {R m:Nat}(a:Fin R→Fin m→F)(Y:Fin R→P)
    (h:∀ l,(rowComb a Y).coeff l=0):∑ j,fromWord (a j)*Y j=0:=by
  rw [←row_comb_eq]
  ext l
  simp [h]

#print axioms cancellation
#print axioms relation_unique
#print axioms row_comb_eq
#print axioms dependence_poly
end
end ATG.G2764.Poly
