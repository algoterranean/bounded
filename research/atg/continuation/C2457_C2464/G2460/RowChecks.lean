import PackSemanticCore
import PaperIIPCMVerifyFull
import PaperIISourceGuardedIteration

namespace ATG.PaperII.BatchRegion2460
open BatchModel BatchRuntime2443
open PCMRecordFields PCMKernelClosure PCMRecordLocal
open PaperI.Native ConePack

def rowWitnessCheck (w : Word) : Bool :=
  !(nth 1 w == [true]) || verifyPair (pairRaw (nth 0 w) (nth 2 w))

theorem rowWitnessCheck_rep : BRep rowWitnessCheck := by
  apply PCMBooleanClosure.disjunction
  · exact PCMBooleanClosure.complement _ (PCMBooleanComp.boolComp (eqConst [true]) _ (eqConst_rep _) (nth_rep 1))
  · exact PCMBooleanComp.boolComp _ _
      PCMVerifyFull.verify (PCMPairFull.pair _ _ (nth_rep 0) (nth_rep 2))

theorem rowWitnessCheck_exact (r : BatchModel.Row) :
    rowWitnessCheck (rowEncode r) = rowOnly r := by
  unfold rowWitnessCheck rowOnly rowEncode verifyPair
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),left_pair,right_pair]
  change (!([r.bit] == [true]) || RawParser.verify r.raw r.witness) = _
  cases h:r.bit <;> simp [h,val]

def rowRaw (w : Word) : Word := SourceGuardedIteration.clamped w (nth 0 w)

theorem rowRaw_rep : WRep rowRaw :=
  SourceGuardedIteration.clamped_rep _ _ PCMIdentity.identity_rep (nth_rep 0)

theorem rowRaw_bound (w : Word) : (rowRaw w).length≤w.length := by
  unfold rowRaw
  rw [SourceGuardedIteration.clamped_exact]
  exact List.length_take_le _ _

theorem rowRaw_exact (r : BatchModel.Row) : rowRaw (rowEncode r)=r.raw := by
  unfold rowRaw
  rw [SourceGuardedIteration.clamped_exact]
  unfold rowEncode
  rw [nth_encode _ _ (by simp)]
  change r.raw.take (encode [r.raw,[r.bit],r.witness]).length = r.raw
  apply List.take_of_length_le
  rw [ConePack.encode_exact]
  simp
  omega

def rowIsNeg (w : Word) : Bool := nth 1 w == [false]

theorem rowIsNeg_rep : BRep rowIsNeg :=
  PCMBooleanComp.boolComp (eqConst [false]) _ (eqConst_rep _) (nth_rep 1)

theorem rowIsNeg_exact (r : BatchModel.Row) : rowIsNeg (rowEncode r) = !r.bit := by
  unfold rowIsNeg rowEncode
  rw [nth_encode _ _ (by simp)]
  cases r.bit <;> rfl

#print axioms rowWitnessCheck_rep
#print axioms rowWitnessCheck_exact
#print axioms rowRaw_rep
#print axioms rowRaw_bound
#print axioms rowRaw_exact
#print axioms rowIsNeg_rep
#print axioms rowIsNeg_exact
end ATG.PaperII.BatchRegion2460
