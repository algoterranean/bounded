import PaperIVPowerJacobian1087
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

namespace ATG.PaperIVPowerChain1087
open MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K]
variable {σ : Type*} [Fintype σ]

noncomputable def directional (x h:σ→K)(f:MvPolynomial σ K):K :=
  ∑ j,eval x (pderiv j f)*h j

theorem directional_X (x h:σ→K)(i:σ):
    directional x h (X i)=h i :=by
  classical
  simp [directional,pderiv_X,Pi.single_apply]

theorem directional_C (x h:σ→K)(a:K):
    directional x h (C a)=0 :=by
  classical
  simp [directional]

theorem directional_sub (x h:σ→K)(f g:MvPolynomial σ K):
    directional x h (f-g)=directional x h f-directional x h g :=by
  classical
  simp [directional,sub_mul,Finset.sum_sub_distrib]

theorem directional_mul (x h:σ→K)(f g:MvPolynomial σ K):
    directional x h (f*g)=directional x h f*eval x g+eval x f*directional x h g :=by
  classical
  unfold directional
  simp_rw [pderiv_mul,map_add,map_mul,add_mul]
  rw [Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  · rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring

theorem directional_sq (x h:σ→K)(i:σ):
    directional x h ((X i)^2)=2*x i*h i :=by
  rw [pow_two,directional_mul,directional_X,eval_X]
  ring

#print axioms directional_X
#print axioms directional_mul
end ATG.PaperIVPowerChain1087
