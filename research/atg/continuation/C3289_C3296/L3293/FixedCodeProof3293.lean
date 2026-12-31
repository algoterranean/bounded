import CertifiedTimeout3293
import GodelConsequences2805
namespace ATG.PAResearch.L3293
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L2709 ATG.PAResearch.L3285
open Arithmetic (feval)
set_option maxHeartbeats 3000000
attribute [local irreducible] certBoth3293 certTimeout3293 PA_TDec
-- Any actual closed term naming one candidate code; no invented oracle.
def fixedCert3293(t:PATerm):DFormula:=substF (fun _=>t) certBoth3293
def fixedTimeout3293(t:PATerm):DFormula:=substF (fun _=>t) certTimeout3293

theorem fixedCertClosed3293(t:PATerm)(ht:TBound2805 0 t):FBound2805 0 (fixedCert3293 t):=by
  unfold fixedCert3293
  exact substF_allbound2805 (fun _=>ht) _

theorem fixedTimeoutClosed3293(t:PATerm)(ht:TBound2805 0 t):FBound2805 0 (fixedTimeout3293 t):=by
  unfold fixedTimeout3293
  exact substF_allbound2805 (fun _=>ht) _

theorem fixedTimeoutImp3293(A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env)(t:PATerm):
    feval A ρ (.imp (.neg PA_TDec) (.imp (fixedCert3293 t) (fixedTimeout3293 t))):=by
  intro hD hc
  unfold fixedCert3293 at hc
  unfold fixedTimeout3293
  rw [Arithmetic.substF_eval] at hc ⊢
  apply certTimeoutConsequence3293 A P
  · intro h
    exact hD ((actual_named_PA_nonzero A P ρ).mpr ((actual_named_PA_nonzero A P _).mp h))
  · exact hc

-- Standard first-order completeness interface named explicitly, as before.
theorem fixedTimeoutProof3293(hc:HilbertComplete2805)(t:PATerm):
    Nonempty (HilbertPA (.imp (.neg PA_TDec) (.imp (fixedCert3293 t) (fixedTimeout3293 t)))):=
  hc _ (fun A P ρ=>fixedTimeoutImp3293 A P ρ t)

theorem fixedTimeoutObstruction3293(hc:HilbertComplete2805)(t:PATerm)
    (hp:Nonempty (HilbertPA (fixedCert3293 t)))
    (hn:¬Nonempty (HilbertPA (fixedTimeout3293 t))):
    ¬Nonempty (HilbertPA (.neg PA_TDec)):=by
  rintro ⟨p⟩
  obtain ⟨q⟩:=fixedTimeoutProof3293 hc t
  obtain ⟨r⟩:=hp
  exact hn ⟨.mp (.mp q p) r⟩

-- In arbitrary PA models the corresponding normalized proof predicates
-- are linked by actual HBL1/HBL2 (including nonstandard proof codes).
theorem fixedTimeoutInternal3293(hc:HilbertComplete2805)(t:PATerm)
    (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env)
    (hD:feval A ρ (normOf2797 (.neg PA_TDec)))
    (hC:feval A ρ (normOf2797 (fixedCert3293 t))):
    feval A ρ (normOf2797 (fixedTimeout3293 t)):=by
  obtain ⟨p⟩:=fixedTimeoutProof3293 hc t
  exact normHBL2_fixed A P ρ _ _ (normHBL2_fixed A P ρ _ _ (normHBL1_fixed A P ρ p) hD) hC

#print axioms fixedCertClosed3293
#print axioms fixedTimeoutClosed3293
#print axioms fixedTimeoutImp3293
#print axioms fixedTimeoutProof3293
#print axioms fixedTimeoutObstruction3293
#print axioms fixedTimeoutInternal3293
end ATG.PAResearch.L3293
