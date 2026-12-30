import LeastBridge2829
import ProofBridge2813
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2589 ATG.PAResearch.L2709
open Arithmetic (feval push)
set_option maxHeartbeats 1000000

-- Literal pure-arithmetic totality sentence with normalization of every
-- extraneous environment coordinate, leaving exactly [k,e,d].
def leastNormMap2829:TS
  | 0=>.var 0
  | 1=>.var 1
  | 2=>.var 2
  | _=>.zero

def totalLeastD2829(f:DFormula):DFormula:=
  .all (.all (.ex (substF leastNormMap2829 (leastFormula2829 f))))

theorem totalLeastD_model2829 (A:Arithmetic.{0})(f:DFormula)(ρ:A.Env):
    feval A ρ (totalLeastD2829 f)↔
      ∀e d,∃k,feval A (searchEnv2829 A k e d) (leastFormula2829 f):=by
  change (∀d e, ∃k,feval A (push k (push e (push d ρ))) (substF _ _))↔_
  have he(k e d:A.α):Arithmetic.envT A (push k (push e (push d ρ))) leastNormMap2829=searchEnv2829 A k e d:=by
    funext i
    rcases i with _|_|_|i <;> rfl
  simp only [Arithmetic.substF_eval,he]
  exact ⟨fun h e d=>h d e,fun h d e=>h e d⟩

theorem totalLeastClosed2829 (f:DFormula):FBound2805 0 (totalLeastD2829 f):=by
  change FBound2805 3 (substF leastNormMap2829 (leastFormula2829 f))
  apply substF_allbound2805
  intro i
  rcases i with _|_|_|i
  · exact (by omega:0<3)
  · exact (by omega:1<3)
  · exact (by omega:2<3)
  · trivial

theorem normTotal_equiv2829 (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ (totalLeastD2829 pureSigma2Matrix2813)↔¬feval A (fun _=>A.zero) PA_TDec:=by
  rw [totalLeastD_model2829,←nativeLeastTotalIff2829 A P]
  constructor
  · intro h e d
    obtain ⟨k,hk⟩:=h e d
    exact ⟨k,hk,fun j hj=>leastModelUnique2829 A P _ e d j k hj hk⟩
  · intro h e d
    obtain ⟨k,hk,_⟩:=h e d
    exact ⟨k,hk⟩

-- Exact proof-transfer under external textbook completeness. The literal
-- totality target is closed, and its least graph agrees with the
-- primitive recursive standard graph, not an opaque oracle.
theorem proofTotalFromNegative2829 (hc:HilbertComplete2805):
    Nonempty (HilbertPA (.neg PA_TDec))→
      Nonempty (HilbertPA (totalLeastD2829 pureSigma2Matrix2813)):=by
  rintro ⟨h⟩
  exact hc _ (fun A P ρ=>(normTotal_equiv2829 A P ρ).mpr
    (hilbert_sound2805 A P _ h))
#print axioms totalLeastD_model2829
#print axioms totalLeastClosed2829
#print axioms normTotal_equiv2829
#print axioms proofTotalFromNegative2829
end ATG.PAResearch.L2781
