import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Data.Fintype.Basic
namespace ATG.Linear2812
variable {F I J K:Type*} [CommRing F] [Fintype I] [Fintype J] [Fintype K]

/-- Exact coefficient combination, over any commutative ring. -/
theorem combine (a:I→J→F)(l:I→F)(x:J→F):
    (∑ i,l i*(∑ j,a i j*x j)) = ∑ j,(∑ i,l i*a i j)*x j := by
  simp only [Finset.mul_sum,Finset.sum_mul,mul_assoc]
  exact Finset.sum_comm

/-- Project away the private coordinates by a literal left-null combination. -/
theorem interface_projection (a:I→J→F)(c:I→K→F)(l:I→F)(z:J→F)(x:K→F)(b:I→F)
    (hr:∀i,(∑ j,a i j*z j)+(∑ k,c i k*x k)=b i)
    (hz:∀j,(∑ i,l i*a i j)=0):
    (∑ k,(∑ i,l i*c i k)*x k)=∑ i,l i*b i := by
  have h : (∑ i,l i*((∑ j,a i j*z j)+(∑ k,c i k*x k))) = ∑ i,l i*b i := by
    simp only [hr]
  simp only [mul_add,Finset.sum_add_distrib,combine] at h
  simp [hz] at h
  exact h

#print axioms combine
#print axioms interface_projection
end ATG.Linear2812
