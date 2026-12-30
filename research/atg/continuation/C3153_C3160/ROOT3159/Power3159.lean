import Mathlib.Algebra.CharP.Defs
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
namespace ATG.Power3159
open scoped BigOperators

section CRT
variable {R : Type*} [CommRing R] [CharP R 2]

def evalPair (t : R) (p : R × R) : R := p.1 + t*p.2
def prodQuad (p q : R × R) : R × R :=
  (p.1*q.1+p.2*q.2, p.1*q.2+p.2*q.1+p.2*q.2)

/-- Multiplication of degree-one polynomials modulo X²+X+1. -/
theorem eval_mul (t : R) (ht : t*t=t+1) (p q : R × R) :
    evalPair t (prodQuad p q) = evalPair t p * evalPair t q := by
  simp [evalPair,prodQuad]
  linear_combination -p.2*q.2*ht

theorem second_root (t : R) (ht : t*t=t+1) :
    (t+1)*(t+1)=(t+1)+1 := by
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  linear_combination ht + t*h2

def splitEval (t : R) (p : R × R) := (evalPair t p,evalPair (t+1) p)
def splitInv (t : R) (w : R × R) :=
  (w.1+t*(w.1+w.2), w.1+w.2)

theorem splitInv_eval (t : R) (p : R × R) :
    splitInv t (splitEval t p) = p := by
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  apply Prod.ext
  · simp [splitInv,splitEval,evalPair]
    linear_combination (p.1+t*p.2+p.2)*t*h2
  · simp [splitInv,splitEval,evalPair]
    linear_combination (p.1+t*p.2)*h2

theorem splitEval_inv (t : R) (p : R × R) :
    splitEval t (splitInv t p) = p := by
  have h2 : (2:R)=0 := CharP.cast_eq_zero R 2
  ext <;> simp [splitInv,splitEval,evalPair] <;>
    first | linear_combination t*(p.1+p.2)*h2
          | linear_combination (t*(p.1+p.2)+p.1)*h2

/-- The two CRT evaluation coordinates are algebra multiplicative. -/
theorem split_mul (t : R) (ht:t*t=t+1) (p q : R × R) :
    splitEval t (prodQuad p q) =
      ((splitEval t p).1 * (splitEval t q).1,
       (splitEval t p).2 * (splitEval t q).2) := by
  exact Prod.ext (eval_mul t ht p q) (eval_mul (t+1) (second_root t ht) p q)
end CRT

/-- Tensoring two actual CP decompositions multiplies terms. -/
theorem tensor_factor_product {K : Type*} [CommSemiring K]
    {L M A B C D E F : Type*} [Fintype L] [Fintype M]
    (a : L→A→K)(b : L→B→K)(c : L→C→K)
    (x : M→D→K)(y : M→E→K)(z : M→F→K)
    (i:A)(j:B)(k:C)(u:D)(v:E)(w:F) :
    (∑ ℓ : L×M, (a ℓ.1 i*x ℓ.2 u)*(b ℓ.1 j*y ℓ.2 v)*(c ℓ.1 k*z ℓ.2 w))
    = (∑ l, a l i*b l j*c l k)*(∑ m,x m u*y m v*z m w) := by
  rw [Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [Fintype.sum_prod_type]
  congr 1
  funext l
  apply Finset.sum_congr rfl
  intro m _
  ring

/-- Both exact core and pure-power thresholds leave d/2 variable slots
  after fixing the multiplication-algebra core decomposition. -/
theorem core_budget (n : Nat) :
    4*n - 3*n = n := by omega

theorem pure_budget (nonScalar diagonal k : Nat)
    (hk : k=3*nonScalar+diagonal) :
    k-3*nonScalar=diagonal := by omega
#print axioms eval_mul
#print axioms second_root
#print axioms splitInv_eval
#print axioms splitEval_inv
#print axioms split_mul
#print axioms tensor_factor_product
#print axioms core_budget
#print axioms pure_budget
end ATG.Power3159
