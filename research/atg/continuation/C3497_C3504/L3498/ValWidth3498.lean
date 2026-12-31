import CandidateRange3498
import RawSatBridge3205
import LegalCandidate3490
namespace ATG.PAResearch.L3498
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3321 ATG.PAResearch.L3205 ATG.PAResearch.L3370 ATG.PAResearch.L3490 ATG.PAResearch.L3474
open ATG.PAResearch.NativeDynamic2957 ATG.TwoSorted PaperI.Native PaperI.PrefixTokens PaperI.PrefixReverse PaperI.PrefixVerifier PaperI.OrdinaryVerifier ATGPaperIIIV0Arith
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "N" => num M

-- The historical ordinary raw checker itself bounds successful marked
-- candidate width by actual raw payload length n, including empty branch.
-- Stronger than merely some witness of polynomial/exponential size.
include P in
theorem historicalWitnessWidth3498(F x n:A.α)
 (hF:(M).length F=A.succ n)
 (hVal:Check A P rawCheckD (rawEnv A F x)):
 CandidateDomain3498 A P x n:=by
 have hv:Eval M (fun _=>A.zero) (rawInputs M F x) ordinaryRawVerifierFormula:=(rawCheck_exact A P F x).mp hVal
 rcases hv with h|h
 · obtain ⟨m,hm⟩:=(actualRawVerifierFormula_semI (basic_facts M (literalPAV03205 A P) (rawInputs M F x)) (literalPAV03205 A P) (rawInputs M F x) _).mp h
   obtain ⟨hLen,_,_,cap,hx,_,_,hMax,_⟩:=hm
   have hLen':(M).length F=A.succ (A.mul (N 3) m):=by
     rw [actual_suc A P,numNV3085 A P] at hLen;exact hLen
   have hn:n=A.mul (N 3) m:=(C).inj _ _ (hF.symm.trans hLen')
   obtain ⟨t,L,j,p,hg,hl⟩:=hMax
   have hAct:=gramClauseBound3474 A P F m t L hg
   have ha:=nameBoundTokenLength3490 A P F m t L j cap p hl
   have hcap:leP A (A.succ cap) m:=le_trans A C _ _ _ ((succ_le_lt A C _ _).mpr ha)
     (le_trans A C _ _ _ (add_ge_right A C _ _) hAct.2.1)
   have hm3:leP A m n:=by
     rw [hn]
     have he:leP A (N 1) (N 3):=numMono2965 A P 1 3 (by decide)
     have h:=mul_mono_left A C _ _ m he
     have hone:A.mul (N 1) m=m:=by rw [mul_comm A C,numSucc2973 A P 0];exact mul_one A C _
     rw [mul_comm A C m (N 1),mul_comm A C m (N 3),hone] at h;exact h
   refine ⟨A.succ cap,le_trans A C _ _ _ hcap hm3,?_⟩
   unfold Candidate3498
   rw [actual_suc A P,actual_suc A P] at hx;exact hx
 · change (M).length F=(M).one∧(M).bit A.zero F∧(M).length x=(M).one∧(M).bit A.zero x at h
   exact ⟨A.zero,zero_le A C _,h.2.2.1.trans (oneNum3370 A P |>.trans (numSucc2973 A P 0))⟩

include P in
theorem historicalWitnessRange3498(F x n:A.α)
 (hF:(M).length F=A.succ n)
 (hVal:Check A P rawCheckD (rawEnv A F x)):
 ltP A A.zero x∧ltP A x (powRun A P (twoA A) (A.succ n)):=
 (candidateDomainRange3498 A P x n).mp (historicalWitnessWidth3498 A P F x n hF hVal)

#print axioms historicalWitnessWidth3498
#print axioms historicalWitnessRange3498
end ATG.PAResearch.L3498
