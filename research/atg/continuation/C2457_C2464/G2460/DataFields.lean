import DataFieldsCore
import RowChecks
import NativePack2462

namespace ATG.PaperII.BatchRegion2460
open BatchModel
open BatchRuntime2443
open PCMRecordFields PCMKernelClosure PCMRecordLocal PCMRecordHeadStep
open PCMRecordCompose
open PaperI.Native ConePack
open NativePack2462 (selectMap selectMap_rep legalFilter legalFilter_exact legalFilter_rep rowsAll rowsAll_exact rowsAll_rep)
set_option maxHeartbeats 400000

def dataRows (w : Word) : Bool :=
  eqW (fun w=>legalFilter (nth 1 w)) (fun w=>rawsWord (nth 2 w)) w &&
    rowsAll rowWitnessCheck (packDefault (nth 2 w))

theorem dataRows_rep : BRep dataRows :=
  PCMConjunctionFull.conjunction _ _
    (eqW_rep _ _
      (PCMWordCompFull.wordComp legalFilter (nth 1) legalFilter_rep (nth_rep 1))
      (PCMWordCompFull.wordComp rawsWord (nth 2) rawsWord_rep (nth_rep 2)))
    (PCMBooleanComp.boolComp _ _
      (rowsAll_rep _ rowWitnessCheck_rep)
      (PCMWordCompFull.wordComp packDefault (nth 2) packDefault_rep (nth_rep 2)))

theorem dataRows_exact (m : Nat) (a b : Word) :
    dataRows (dataInput m a b) = rowCheck (rosterOf a) (packOf b) := by
  unfold dataRows
  have h1 : nth 1 (dataInput m a b)=a:=nth_encode _ _ (by simp)
  have h2 : nth 2 (dataInput m a b)=b:=nth_encode _ _ (by simp)
  rw [rowCheck_roster]
  unfold eqW eqPair
  simp only [left_pair,right_pair,h1,h2,legalFilter_exact,rawsWord_exact,packDefault_exact]
  have hC : rowsAll rowWitnessCheck (packEncode (packOf b)) =
      (packOf b).rows.all rowOnly := by
    apply Bool.eq_iff_iff.mpr
    rw [packEncode,rowsAll_exact,List.all_eq_true]
    simp [rowWitnessCheck_exact]
  rw [hC]
  have he : (encode (rosterOf a) == encode ((packOf b).rows.map BatchModel.Row.raw)) =
      ((packOf b).rows.map BatchModel.Row.raw == rosterOf a) := by
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq]
    constructor
    · intro h
      have h' := congrArg decode h
      rw [decode_complete,decode_complete] at h'
      exact (Option.some.inj h').symm
    · intro h; rw [h]
  exact congrArg (fun q=>q && (packOf b).rows.all rowOnly) he

def dataNegative (w : Word) : Word := negativesWord (nth 2 w)
theorem dataNegative_rep : WRep dataNegative :=
  PCMWordCompFull.wordComp negativesWord (nth 2) negativesWord_rep (nth_rep 2)
theorem dataNegative_exact (m : Nat) (a b : Word) :
    dataNegative (dataInput m a b) = encode (negativeRaws (packOf b)) := by
  unfold dataNegative
  rw [show nth 2 (dataInput m a b)=b from nth_encode _ _ (by simp),negativesWord_exact]

def dataEmpty (w : Word) : Bool := dataNegative w == [true]
theorem dataEmpty_rep : BRep dataEmpty :=
  PCMBooleanComp.boolComp (eqConst [true]) _ (eqConst_rep _) dataNegative_rep
theorem dataEmpty_exact (m : Nat) (a b : Word) :
    dataEmpty (dataInput m a b) = (negativeRaws (packOf b)).isEmpty := by
  unfold dataEmpty
  rw [dataNegative_exact]
  cases h:negativeRaws (packOf b) with
  | nil=>rfl
  | cons F L=>
    apply Bool.eq_iff_iff.mpr
    simp only [beq_iff_eq,List.isEmpty_cons,Bool.false_eq_true,iff_false]
    intro h'
    have h'' := congrArg decode h'
    change decode (encode (F::L))=decode (encode []) at h''
    rw [decode_complete] at h''
    exact List.noConfusion (Option.some.inj h'')

def dataReceipt (w : Word) : Word := receiptDefault (nth 2 w)
theorem dataReceipt_rep : WRep dataReceipt :=
  PCMWordCompFull.wordComp receiptDefault (nth 2) receiptDefault_rep (nth_rep 2)
theorem dataReceipt_exact (m : Nat) (a b : Word) :
    dataReceipt (dataInput m a b)= (packOf b).receipt := by
  unfold dataReceipt
  rw [show nth 2 (dataInput m a b)=b from nth_encode _ _ (by simp),receiptDefault_exact]

#print axioms dataRows_rep
#print axioms dataRows_exact
#print axioms dataNegative_rep
#print axioms dataNegative_exact
#print axioms dataEmpty_rep
#print axioms dataEmpty_exact
#print axioms dataReceipt_rep
#print axioms dataReceipt_exact
end ATG.PaperII.BatchRegion2460
