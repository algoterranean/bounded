import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases
namespace ATG.C3139
open scoped BigOperators
variable {R:Type*} [CommRing R]

def block (p q a b c:R) : Matrix (Fin 3) (Fin 3) R :=
  !![1,0,a;0,1,b;p,q,c]
theorem block_det (p q a b c:R) :
    Matrix.det (block p q a b c)=c-(p*a+q*b) := by
  rw [Matrix.det_fin_three]
  simp [block]
  ring

def left2 (p q:R) : Matrix (Fin 3) (Fin 2) R := !![1,0;0,1;p,q]
def right2 (a b:R) : Matrix (Fin 2) (Fin 3) R := !![1,0,a;0,1,b]
theorem block_factor (p q a b c:R) (h:c=p*a+q*b) :
    block p q a b c=left2 p q * right2 a b := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [block,left2,right2,Matrix.mul_apply,Fin.sum_univ_two,h]

-- Actual Schaefer–Štefankovič addition and multiplication blocks:
-- const and copy are the addition form with b=0.
theorem add_block_zero (a b c:R) :
    Matrix.det (block 1 1 a b c)=0 ↔ c=a+b := by
  rw [block_det]
  simp only [one_mul]
  exact sub_eq_zero
theorem mul_block_zero (a b c:R) :
    Matrix.det (block (-1) b c a 0)=0 ↔ c=a*b := by
  rw [block_det]
  simp [sub_eq_zero,add_eq_zero_iff_eq_neg,eq_comm,mul_comm]

-- An affine derivative family with original pivots and remaining auxiliary
-- pivots is independent. Original pivots have no other derivative entry;
-- auxiliary pivots may share original entries, whose weights are already 0.
section Pivots
variable {I J X:Type*} [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
theorem derivative_weights_zero (D:Sum I J→X→R)
    (p:I→X) (q:J→X) (w:Sum I J→R)
    (hp:∀i,D (.inl i) (p i)=1)
    (hpo:∀i t,t≠.inl i→D t (p i)=0)
    (hq:∀j,D (.inr j) (q j)=1)
    (hqo:∀j j',j'≠j→D (.inr j') (q j)=0)
    (hz:∀x,∑ t,w t * D t x=0) : ∀t,w t=0 := by
  have hI (i:I):w (.inl i)=0 := by
    have hh:=hz (p i)
    have he:(∑ t,w t*D t (p i))=w (.inl i) := by
      rw [Finset.sum_eq_single (.inl i)]
      · simp [hp]
      · intro b _ hn; simp [hpo i b hn]
      · simp
    rwa [he] at hh
  have hJ (j:J):w (.inr j)=0 := by
    have hh:=hz (q j)
    rw [Fintype.sum_sum_type] at hh
    simp only [hI,zero_mul,Finset.sum_const_zero,zero_add] at hh
    have he:(∑ j', w (.inr j')*D (.inr j') (q j))=w (.inr j) := by
      rw [Finset.sum_eq_single j]
      · simp [hq]
      · intro b _ hn; simp [hqo j b hn]
      · simp
    rwa [he] at hh
  intro t; cases t with
  | inl i => exact hI i
  | inr j => exact hJ j
end Pivots

#print axioms block_det
#print axioms block_factor
#print axioms add_block_zero
#print axioms mul_block_zero
#print axioms derivative_weights_zero
end ATG.C3139
