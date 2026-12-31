import FixedCodeProof3293
import SupportCompact2917
namespace ATG.PAResearch.L3293
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L2709 ATG.PAResearch.L3285
set_option maxHeartbeats 2500000
-- Exactly the body of the literal fixed-code timeout sentence; keep
-- compact numeral instantiation in the same Hilbert proof language.
def timeoutBody3293(t:PATerm):DFormula:=
  substF (under (fun _=>t)) (.imp (dle (.succ .zero) (.var 0)) (.ex
    (dand (.neg (.eq (.var 0) .zero)) (substF (certMap3293 false) timeoutD3285))))
theorem fixedTimeoutBody3293(t:PATerm):fixedTimeout3293 t=.all (timeoutBody3293 t):=rfl

theorem compactTimeoutFamily3293(hc:HilbertComplete2805)(t:PATerm)
    (hp:Nonempty (HilbertPA (fixedCert3293 t)))
    (hD:Nonempty (HilbertPA (.neg PA_TDec))):
    ∃(S:List DFormula)(K C:Nat),∀bs:List Bool,
      ∃q:HilbertPA (compactInstance2893 (timeoutBody3293 t) bs),
      inductionSupport2917 q=S∧stepCount2917 q=K∧hilbertWeight2885 q≤C*(bs.length+1):=by
  obtain ⟨p⟩:=hD
  obtain ⟨q⟩:=fixedTimeoutProof3293 hc t
  obtain ⟨r⟩:=hp
  have h:HilbertPA (fixedTimeout3293 t):=.mp (.mp q p) r
  rw [fixedTimeoutBody3293] at h
  exact fixedSupportCompact2917 _ h

theorem compactTimeoutObstruction3293(hc:HilbertComplete2805)(t:PATerm)
    (hcert:Nonempty (HilbertPA (fixedCert3293 t)))
    (lb:∀(S:List DFormula)(C:Nat),∃bs:List Bool,
      ∀q:HilbertPA (compactInstance2893 (timeoutBody3293 t) bs),supported2917 q S→
         C*(bs.length+1)<hilbertWeight2885 q):
    ¬Nonempty (HilbertPA (.neg PA_TDec)):=by
  apply fixedTimeoutObstruction3293 hc t hcert
  rw [fixedTimeoutBody3293]
  exact fixedSupportObstruction2917 _ lb

theorem compactTimeoutStepObstruction3293(hc:HilbertComplete2805)(t:PATerm)
    (hcert:Nonempty (HilbertPA (fixedCert3293 t)))
    (lb:∀(S:List DFormula)(K:Nat),∃bs:List Bool,
      ∀q:HilbertPA (compactInstance2893 (timeoutBody3293 t) bs),supported2917 q S→
         K<stepCount2917 q):
    ¬Nonempty (HilbertPA (.neg PA_TDec)):=by
  apply fixedTimeoutObstruction3293 hc t hcert
  rw [fixedTimeoutBody3293]
  exact fixedSupportStepObstruction2917 _ lb

#print axioms fixedTimeoutBody3293
#print axioms compactTimeoutFamily3293
#print axioms compactTimeoutObstruction3293
#print axioms compactTimeoutStepObstruction3293
end ATG.PAResearch.L3293
