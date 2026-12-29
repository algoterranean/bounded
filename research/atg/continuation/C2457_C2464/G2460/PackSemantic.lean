import PackSemanticCore
import NativeRows2462

namespace ATG.PaperII.BatchRegion2460
open BatchModel
open BatchRuntime2443 (rowDecode rowEncode packDecode packEncode parseRows parseRowsRoundtrip packRoundtrip
  rowDecode_sound packDecode_sound parseRows_sound defaultPack)
open PCMRecordFields PCMKernelClosure PCMRecordCompose
open PaperI.Native ConePack
set_option maxHeartbeats 1800000

theorem actual_packValid_exact (w : Word) :
    NativePack2462.packValid w = true ↔ (packDecode w).isSome=true :=
  packValid_exact NativePack2462.rowsAll NativePack2462.rowsAll_exact w

def rowsDefault (w : Word) : Word :=
  if NativePack2462.packValid w then nth 0 w else [true]

def receiptDefault (w : Word) : Word :=
  if NativePack2462.packValid w then nth 1 w else []

theorem rowsDefault_rep : WRep rowsDefault :=
  PCMConditionalWord.ifWord_rep _ _ _ NativePack2462.packValid_rep (nth_rep 0) (ProducerBasic.const_rep _)
theorem receiptDefault_rep : WRep receiptDefault :=
  PCMConditionalWord.ifWord_rep _ _ _ NativePack2462.packValid_rep (nth_rep 1) (ProducerBasic.const_rep _)

theorem rowsDefault_exact (w : Word) :
    rowsDefault w = encode ((packOf w).rows.map rowEncode) := by
  unfold rowsDefault packOf
  cases h:packDecode w with
  | none =>
    have h0 : NativePack2462.packValid w = false := by
      apply Bool.eq_false_of_not_eq_true
      rw [actual_packValid_exact,h]
      simp
    simp [h0,h,defaultPack,encode]
  | some p =>
    have h1 : NativePack2462.packValid w = true := by rw [actual_packValid_exact,h];rfl
    simp only [h1,ite_true,Option.getD_some]
    rw [←packDecode_sound _ _ h,packEncode,nth_encode _ _ (by simp)]
    rfl

theorem receiptDefault_exact (w : Word) :
    receiptDefault w = (packOf w).receipt := by
  unfold receiptDefault packOf
  cases h:packDecode w with
  | none =>
    have h0 : NativePack2462.packValid w = false := by
      apply Bool.eq_false_of_not_eq_true
      rw [actual_packValid_exact,h]
      simp
    simp [h0,h,defaultPack]
  | some p =>
    have h1 : NativePack2462.packValid w = true := by rw [actual_packValid_exact,h];rfl
    simp only [h1,ite_true,Option.getD_some]
    rw [←packDecode_sound _ _ h,packEncode,nth_encode _ _ (by simp)]
    rfl

#print axioms actual_packValid_exact
#print axioms rowsDefault_rep
#print axioms receiptDefault_rep
#print axioms rowsDefault_exact
#print axioms receiptDefault_exact
end ATG.PaperII.BatchRegion2460
