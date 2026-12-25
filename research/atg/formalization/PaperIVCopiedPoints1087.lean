import PaperIVCopiedNormalize1087
import PaperIVGeneralRoots1087

namespace ATG.PaperIVPowerChain1087
open MvPolynomial
variable {K:Type*} [Field K]
set_option linter.unusedSimpArgs false

def CopiedPoint (n:Nat)(a:K):Type _ :=
  {z:PairIndex n→K // ∀ r,eval z (copiedRow n a r)=0}

theorem copied_solution_eq (n:Nat)(a:K)(z:PairIndex n→K)
    (h:∀ r,eval z (copiedRow n a r)=0):
    ∀ i,z (i,true)=z (i,false) :=by
  intro i
  have hh:=h (i,false)
  simpa [copiedRow,sub_eq_zero] using hh

theorem copied_solution_affine (n:Nat)(a:K)(z:PairIndex n→K)
    (h:∀ r,eval z (copiedRow n a r)=0):
    Affine n 2 a (fun i=>z (i,false)) :=by
  have he:=copied_solution_eq n a z h
  refine ⟨?_,?_⟩
  · intro i
    have hh:=h (i.castSucc,true)
    have hi:i.castSucc.val<n:=i.isLt
    simpa [copiedRow,hi,he,pow_two,sub_eq_zero] using hh
  · have hh:=h (Fin.last n,true)
    simpa [copiedRow,he,pow_two,sub_eq_zero] using hh

noncomputable def copiedPointEquiv (n:Nat)(a:K):Point n 2 a ≃ CopiedPoint n a where
  toFun y:=⟨copiedPoint y.val,copied_row_eval n a y.val y.property⟩
  invFun z:=⟨fun i=>z.val (i,false),copied_solution_affine n a z.val z.property⟩
  left_inv y:=rfl
  right_inv z:=by
    apply Subtype.ext
    funext r
    rcases r with ⟨i,b⟩
    cases b
    · rfl
    · exact (copied_solution_eq n a z.val z.property i).symm

theorem copied_point_transverse (n:Nat)(a:K)(ha:a≠0)(h2:(2:K)≠0)
    (z:CopiedPoint n a):
    ∃ y:Point n 2 a,copiedPoint y.val=z.val ∧ Matrix.det (copiedJacobian n a y.val)≠0 :=by
  let y:Point n 2 a:=(copiedPointEquiv n a).symm z
  exact ⟨y,congrArg Subtype.val ((copiedPointEquiv n a).apply_symm_apply z),
    copied_jacobian_det_nonzero n a y.val ha h2 y.property⟩

section F5
open Polynomial
open ATG.FivePowerDegree
open ATG.PaperIVGeneralDegree1087
variable {E:Type*} [Field E] [Algebra (ZMod 5) E]
local instance : Fact (Nat.Prime 5):=⟨by decide⟩

theorem copied_F5_point_card (n:Nat)
    (hsplit:((Polynomial.X^(2^(n+1))-Polynomial.C (2:ZMod 5):(ZMod 5)[X]).map (algebraMap (ZMod 5) E)).Splits):
    Nat.card (CopiedPoint n (algebraMap (ZMod 5) E 2))=2^(n+1):=by
  rw [←Nat.card_congr (copiedPointEquiv n (algebraMap (ZMod 5) E 2))]
  apply power_chain_point_card n 2 (by decide) _ _ (2:ZMod 5) _ (by decide) hsplit
  · intro p hp hdiv
    have he:p=2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp hdiv |>.resolve_left hp.ne_one
    subst p
    decide
  · intro _; decide
  · have h:=two_root_order (K:=ZMod 5) (r:=2) 0 (by norm_num)
    simpa using h

end F5
#print axioms copiedPointEquiv
#print axioms copied_point_transverse
#print axioms copied_F5_point_card
end ATG.PaperIVPowerChain1087
