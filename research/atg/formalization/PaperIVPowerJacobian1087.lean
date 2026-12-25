import PaperIVPowerChain1087
import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.LinearAlgebra.Matrix.Block

/-! Actual multivariate polynomial Jacobian of the affine chart, not
an assumed triangular determinant. The unscaled terminal equation is
X_n^d - a, and the preceding rows X_(i+1) - X_i^d. -/
namespace ATG.PaperIVPowerChain1087
open MvPolynomial
variable {K : Type*} [Field K]
set_option linter.unusedSimpArgs false

noncomputable def affineRow (n d:Nat)(a:K)(i:Fin (n+1)):MvPolynomial (Fin (n+1)) K :=
  if hi:i.val<n then X (⟨i.val+1,by omega⟩:Fin (n+1))-(X i)^d
  else (X i)^d-C a

noncomputable def jacobian (n d:Nat)(a:K)(y:Fin (n+1)→K):
    Matrix (Fin (n+1)) (Fin (n+1)) K :=
  fun i j=>eval y (pderiv j (affineRow n d a i))

theorem row_eval (n d:Nat)(a:K)(y:Fin (n+1)→K)(h:Affine n d a y)(i:Fin (n+1)):
    eval y (affineRow n d a i)=0 :=by
  unfold affineRow
  split
  · rename_i hi
    simp only [map_sub,eval_X,map_pow]
    let j:Fin n:=⟨i.val,hi⟩
    have h1:j.castSucc=i:=Fin.ext rfl
    have h2:j.succ=(⟨i.val+1,by omega⟩:Fin (n+1)):=rfl
    rw [←h2,←h1,h.1 j,sub_self]
  · rename_i hi
    have hlast:i=Fin.last n:=Fin.ext (by simp;omega)
    simp only [map_sub,eval_X,map_pow,eval_C,hlast,h.2,sub_self]

theorem jacobian_diagonal (n d:Nat)(a:K)(y:Fin (n+1)→K)(i:Fin (n+1)):
    jacobian n d a y i i =
      if i.val<n then -((d:K)*y i^(d-1)) else (d:K)*y i^(d-1) :=by
  unfold jacobian affineRow
  split
  · rename_i hi
    have hne:(⟨i.val+1,by omega⟩:Fin (n+1))≠i:=by
      intro he; have hh:=congrArg Fin.val he; simp at hh
    simp [map_sub,pderiv_X_of_ne hne,pderiv_pow]
  · simp [map_sub,pderiv_pow,pderiv_C]

theorem jacobian_upper (n d:Nat)(a:K)(y:Fin (n+1)→K):
    (jacobian n d a y).BlockTriangular id :=by
  intro i j hj
  have hij : j < i := hj
  have hne:i≠j:=ne_of_gt hij
  unfold jacobian affineRow
  split
  · rename_i hi
    have hnext:(⟨i.val+1,by omega⟩:Fin (n+1))≠j:=by
      intro he
      have hh:=congrArg Fin.val he
      have hlt : j.val < i.val := hij
      simp at hh
      omega
    simp [map_sub,pderiv_X_of_ne hnext,pderiv_X_of_ne hne,pderiv_pow]
  · simp [map_sub,pderiv_X_of_ne hne,pderiv_pow,pderiv_C]

theorem jacobian_det_nonzero (n d:Nat)(a:K)(y:Fin (n+1)→K)
    (ha:a≠0)(hd:(d:K)≠0)(h:Affine n d a y):
    Matrix.det (jacobian n d a y)≠0 :=by
  rw [Matrix.det_of_upperTriangular (jacobian_upper n d a y)]
  apply Finset.prod_ne_zero_iff.mpr
  intro i hi
  rw [jacobian_diagonal]
  have hd':d≠0:=by intro e;subst d;simp at hd
  have hn : (d:K)*y i^(d-1)≠0 :=mul_ne_zero hd (pow_ne_zero (d-1) (affine_nonzero n d a y ha hd' h i))
  split
  · exact neg_ne_zero.mpr hn
  · exact hn

#print axioms row_eval
#print axioms jacobian_det_nonzero
end ATG.PaperIVPowerChain1087
