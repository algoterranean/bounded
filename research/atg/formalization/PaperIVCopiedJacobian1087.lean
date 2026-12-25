import PaperIVDirectional1087

/-! The copied three-local family uses two actual P1 factors per stage.
After chart normalization the copy rows and recurrence are literal
multivariate polynomials. The derivative kernel is zero: copy rows
identify tangent coordinates, and the remaining directional equations
are exactly those of the affine power-chain Jacobian. -/
namespace ATG.PaperIVPowerChain1087
open MvPolynomial
open scoped BigOperators
variable {K : Type*} [Field K]
set_option linter.unusedSimpArgs false

abbrev PairIndex (n:Nat):=Fin (n+1)×Bool
def copiedPoint {n:Nat}(y:Fin (n+1)→K):PairIndex n→K:=fun p=>y p.1

noncomputable def copiedRow (n:Nat)(a:K)(p:PairIndex n):MvPolynomial (PairIndex n) K :=
  if p.2=false then X (p.1,true)-X (p.1,false)
  else if hi:p.1.val<n then X ((⟨p.1.val+1,by omega⟩:Fin (n+1)),false)-X (p.1,false)*X (p.1,true)
  else X (p.1,false)*X (p.1,true)-C a

noncomputable def copiedJacobian (n:Nat)(a:K)(y:Fin (n+1)→K):Matrix (PairIndex n) (PairIndex n) K :=
  fun i j=>eval (copiedPoint y) (pderiv j (copiedRow n a i))

theorem copied_row_eval (n:Nat)(a:K)(y:Fin (n+1)→K)(h:Affine n 2 a y)(p:PairIndex n):
    eval (copiedPoint y) (copiedRow n a p)=0 :=by
  rcases p with ⟨i,b⟩
  cases b
  · simp [copiedRow,copiedPoint]
  · by_cases hi:i.val<n
    · let j:Fin n:=⟨i.val,hi⟩
      have he:j.castSucc=i:=Fin.ext rfl
      have hs:j.succ=(⟨i.val+1,by omega⟩:Fin (n+1)):=rfl
      simp only [copiedRow,Bool.true_eq_false,if_false,hi,dif_pos,map_sub,map_mul,eval_X,copiedPoint]
      rw [←hs,←he,h.1 j,pow_two,sub_self]
    · have he:i=Fin.last n:=Fin.ext (by simp;omega)
      subst i
      have ht : y (Fin.last n) * y (Fin.last n)=a:=by simpa [pow_two] using h.2
      simp [copiedRow,copiedPoint,ht]

theorem copied_direction_copy (n:Nat)(a:K)(y:Fin (n+1)→K)(h:PairIndex n→K)(i:Fin (n+1)):
    directional (copiedPoint y) h (copiedRow n a (i,false))=h (i,true)-h (i,false) :=by
  simp [copiedRow,directional_sub,directional_X]

theorem copied_direction_main (n:Nat)(a:K)(y:Fin (n+1)→K)(h:PairIndex n→K)
    (he:∀ i,h (i,true)=h (i,false))(i:Fin (n+1)):
    directional (copiedPoint y) h (copiedRow n a (i,true)) =
      directional y (fun j=>h (j,false)) (affineRow n 2 a i) :=by
  by_cases hi:i.val<n
  · simp only [copiedRow,Bool.true_eq_false,if_false,hi,dif_pos,affineRow,directional_sub,
      directional_X,directional_mul,eval_X,copiedPoint,directional_sq,he]
    ring
  · simp [copiedRow,hi,affineRow,directional_sub,directional_C,directional_mul,directional_X,
      copiedPoint,directional_sq,he]
    ring

theorem copied_jacobian_kernel_zero (n:Nat)(a:K)(y:Fin (n+1)→K)(ha:a≠0)(h2:(2:K)≠0)
    (hY:Affine n 2 a y)(h:PairIndex n→K)
    (hK:(copiedJacobian n a y).mulVec h=0):h=0 :=by
  have he (i:Fin (n+1)):h (i,true)=h (i,false) :=by
    have hh:=congrFun hK (i,false)
    change directional (copiedPoint y) h (copiedRow n a (i,false))=0 at hh
    rw [copied_direction_copy] at hh
    exact sub_eq_zero.mp hh
  have hj:(jacobian n 2 a y).mulVec (fun i=>h (i,false))=0:=by
    funext i
    change directional y (fun j=>h (j,false)) (affineRow n 2 a i)=0
    rw [←copied_direction_main n a y h he i]
    exact congrFun hK (i,true)
  have hU:IsUnit (jacobian n 2 a y):=
    (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr
      (jacobian_det_nonzero n 2 a y ha (by simpa using h2) hY))
  have hI:=Matrix.mulVec_injective_iff_isUnit.mpr hU
  have hh:(fun i=>h (i,false))=0:=hI (hj.trans (Matrix.mulVec_zero _).symm)
  funext p
  rcases p with ⟨i,b⟩
  cases b
  · exact congrFun hh i
  · rw [he]
    exact congrFun hh i

theorem copied_jacobian_det_nonzero (n:Nat)(a:K)(y:Fin (n+1)→K)(ha:a≠0)(h2:(2:K)≠0)
    (hY:Affine n 2 a y): Matrix.det (copiedJacobian n a y)≠0 :=by
  have hI:Function.Injective (copiedJacobian n a y).mulVec:=by
    intro h g he
    have hk:(copiedJacobian n a y).mulVec (h-g)=0:=by rw [Matrix.mulVec_sub,he,sub_self]
    exact sub_eq_zero.mp (copied_jacobian_kernel_zero n a y ha h2 hY (h-g) hk)
  exact ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.mulVec_injective_iff_isUnit.mp hI)).ne_zero

#print axioms copied_row_eval
#print axioms copied_jacobian_det_nonzero
end ATG.PaperIVPowerChain1087
