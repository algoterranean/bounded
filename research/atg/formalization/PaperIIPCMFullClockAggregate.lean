import PaperIIPCMFullClockFront
import PaperIIPCMPermitTableAlgebra
set_option maxHeartbeats 500000
namespace ATG.PaperII.PCMFullClockAggregate
open PaperI.Native PCMKernelClosure PCMRecordHeadStep
open PCMFullClockFront PCMPermitTableAlgebra

/-- Use the literal supplied descriptor's positive degree: query
exactly indices 0,...,d-1, never d+1 or a decoded binary power. -/
def lastIdx (w:Word):Word := predWord (expectedDegree w)
theorem lastIdx_rep:WRep lastIdx:=
  PCMWordCompFull.wordComp predWord expectedDegree predWord_rep expectedDegree_rep

/-- Algebra's table supplies (index, context); the checked local
recurrence consumes (context, index). Both use actual raw pairing. -/
def indexedSwap (w:Word):Bool:=indexed (pairRaw (right w) (left w))
theorem indexedSwap_rep:BRep indexedSwap :=
  PCMBooleanComp.boolComp indexed (fun w=>pairRaw (right w) (left w)) indexed_rep
    (PCMPairFull.pair _ _ PCMRight.right_rep PCMLeft.left_rep)

def clockCheck (w:Word):Bool:=front w && allOf indexedSwap lastIdx id w

theorem clockCheck_rep (K:PTable):BRep clockCheck :=
  PCMConjunctionFull.conjunction _ _ front_rep
    (allOf_rep K indexedSwap lastIdx id indexedSwap_rep lastIdx_rep PCMIdentity.identity_rep)

/-- This is the actual full-clock predicate from the original
PCMClocked.exactClock, not just an upper clock bound. -/
theorem clockCheck_exact (r:PCMEnum.Routine) (F:Word) (c:PCMNativeCert.Cert):
    clockCheck (suppliedClock r F c)=PCMClocked.exactClock F r.degree c:=by
  apply Bool.eq_iff_iff.mpr
  rw [clockCheck,Bool.and_eq_true,allOf_exact,exactClock_indexed]
  obtain ⟨_,_,_,_,he,_,_⟩:=supplied_fields r F c
  have hlen:(lastIdx (suppliedClock r F c)).length=r.degree-1:=by
    rw [lastIdx,he,predWord_unary,List.length_replicate]
  have hd:0<r.degree:=by simp [PCMEnum.Routine.degree]
  simp only [indexedSwap,id,left_pair,right_pair,hlen]
  constructor
  · rintro ⟨hf,h⟩
    exact ⟨hf,fun i hi=>h i (by omega)⟩
  · rintro ⟨hf,h⟩
    exact ⟨hf,fun i hi=>h i (by omega)⟩
#print axioms lastIdx_rep
#print axioms indexedSwap_rep
#print axioms clockCheck_rep
#print axioms clockCheck_exact
end ATG.PaperII.PCMFullClockAggregate
