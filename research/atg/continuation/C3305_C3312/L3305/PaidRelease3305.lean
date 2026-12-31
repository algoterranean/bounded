import Persistent3293
namespace ATG.PAResearch.L3305
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3293
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
-- A proof-bearing native implementation MUST establish this actual
-- extraction from its first NO record; not from mere short existence.
def PaidNoRelease3305 (e:A.α) (R:A.α→A.α→Prop):Prop :=
  ∀q b n t Z F,
    Eval M (stepEnvI M q b n t A.zero A.zero) (stringsI M e Z F) (firstRecord false)→
    ∃w,R F w∧leP A ((M).length w) t

include P in
theorem polynomialElapsedBoundsProof3305(e d:A.α)(R:A.α→A.α→Prop)
    (hsolve:∀F,F≠A.zero→Good3293 A P e d F)
    (hpaid:PaidNoRelease3305 A P e R):
    ∀F,F≠A.zero→¬NumericSat A P F→
    ∃n T w,(M).length F=A.succ n∧PowGraph A P (A.add n (twoA A)) d T∧
      R F w∧leP A ((M).length w) T:=by
  intro F hF hs
  have ht:NumericTerminal A P false e F d:=by
    rcases hsolve F hF with ⟨_,hv⟩|⟨ht,_⟩
    · exact False.elim (hs hv)
    · exact ht
  obtain ⟨q,b,n,t,Z,T,hr,hpow,hbound⟩:=powerFirst3277 A P false e F d ht
  obtain ⟨w,hw,hlen⟩:=hpaid q b n t Z F hr
  have hW:=prefixFromTrace3269 A P q b n t e Z F ((firstRecordExact3229 A P q b n t e Z F false).mp hr).1
  exact ⟨n,T,w,hW.lenF,hpow,hw,le_trans A C _ _ _ hlen hbound⟩
#print axioms polynomialElapsedBoundsProof3305
end ATG.PAResearch.L3305
