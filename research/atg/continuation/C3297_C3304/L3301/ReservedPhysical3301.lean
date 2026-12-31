import ExhaustiveLower3301
import LegalCert3301
namespace ATG.PAResearch.L3301
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L3277 ATG.PAResearch.L3293
open PaperI.NativeSATCode
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "M" => actual_PA_words A P
local notation "codeW" => embedWord2973 A nativeWord
include P in
theorem reservedPhysicalLower3301(F n p d T:A.α)
    (hf:legal2933 A P F)(hs:¬NumericSat A P F)(hF:(M).length F=A.succ n)
    (hp:PowGraph A P (twoA A) n p)(hT:PowGraph A P (A.add n (twoA A)) d T)(h:ltP A T p):
    PhysicalTimeout3277 A P codeW F d:=by
  have hnonzero:F≠A.zero:=by
    have hm:=hf.2
    rw [markCheck_exact A P,actual_marker_sem A P,actual_marked_nonzero A P] at hm
    exact hm
  have hv:NumericValid A P codeW:=by
    obtain ⟨D,_,ht|ht⟩:=reservedLegalTotal3301 A P F hf
    · exact numeric_terminal_implies_valid A P true codeW F D ht.1
    · exact numeric_terminal_implies_valid A P false codeW F D ht.1
  have ht:=exhaustiveTimeoutLower3301 A P F n p d T hf hs hF hp hT h
  exact (physicalTimeoutExact3277 A P codeW F d hv hnonzero).mpr ⟨ht false,ht true⟩
#print axioms reservedPhysicalLower3301
end ATG.PAResearch.L3301
