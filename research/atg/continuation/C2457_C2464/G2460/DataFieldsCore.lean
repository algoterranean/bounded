import PackSemantic
import RowChecks
import NativePack2462

namespace ATG.PaperII.BatchRegion2460
open BatchModel
open BatchRuntime2443
open PCMRecordFields PCMKernelClosure PCMRecordLocal PCMRecordHeadStep
open PCMRecordCompose
open PaperI.Native ConePack
open NativePack2462 (selectMap selectMap_rep legalFilter legalFilter_exact legalFilter_rep rowsAll rowsAll_exact rowsAll_rep)
set_option maxHeartbeats 300000

def packDefault (w : Word) : Word :=
  if NativePack2462.packValid w then w else packEncode defaultPack

theorem packDefault_rep : WRep packDefault :=
  PCMConditionalWord.ifWord_rep _ _ _ NativePack2462.packValid_rep PCMIdentity.identity_rep (ProducerBasic.const_rep _)

theorem packDefault_exact (w : Word) : packDefault w = packEncode (packOf w) := by
  unfold packDefault packOf
  cases h:packDecode w with
  | none =>
    have h0 : NativePack2462.packValid w = false := by
      apply Bool.eq_false_of_not_eq_true
      rw [actual_packValid_exact,h]
      simp
    simp [h0,h]
  | some p =>
    have h1 : NativePack2462.packValid w = true := by rw [actual_packValid_exact,h];rfl
    simp only [h1,ite_true,Option.getD_some]
    exact (packDecode_sound _ _ h).symm

def constTrue : Word→Bool := fun _=>true
theorem constTrue_rep : BRep constTrue := by
  have h := PCMBooleanComp.boolComp (eqConst []) (fun _=>[]) (eqConst_rep []) (ProducerBasic.const_rep [])
  simpa [constTrue,eqConst] using h

def rawsWord (w : Word) : Word := selectMap constTrue rowRaw (rowsDefault w)
theorem rawsWord_rep : WRep rawsWord :=
  PCMWordCompFull.wordComp (selectMap constTrue rowRaw) rowsDefault (selectMap_rep constTrue rowRaw constTrue_rep rowRaw_rep rowRaw_bound) rowsDefault_rep

theorem rawsWord_exact (w : Word) : rawsWord w = encode ((packOf w).rows.map BatchModel.Row.raw) := by
  unfold rawsWord selectMap NativePack2462.mapped
  rw [rowsDefault_exact,decode_complete]
  congr 1
  change (List.map rowRaw (List.filter constTrue ((packOf w).rows.map rowEncode))) = _
  induction (packOf w).rows with
  | nil=>rfl
  | cons r L ih=>simp [constTrue,rowRaw_exact,ih]

def negativesWord (w : Word) : Word := selectMap rowIsNeg rowRaw (rowsDefault w)
theorem negativesWord_rep : WRep negativesWord :=
  PCMWordCompFull.wordComp (selectMap rowIsNeg rowRaw) rowsDefault (selectMap_rep rowIsNeg rowRaw rowIsNeg_rep rowRaw_rep rowRaw_bound) rowsDefault_rep

theorem negatives_map (L : List BatchModel.Row) :
    NativePack2462.mapped rowIsNeg rowRaw (L.map rowEncode) = negativeRaws ⟨L,[]⟩ := by
  induction L with
  | nil=>rfl
  | cons r L ih=>
    unfold NativePack2462.mapped at *
    simp only [List.map_cons,List.filter_cons,rowIsNeg_exact,negativeRaws] at *
    cases h:r.bit <;> simp [h,rowRaw_exact] at * <;> exact ih

theorem negativesWord_exact (w : Word) : negativesWord w = encode (negativeRaws (packOf w)) := by
  unfold negativesWord selectMap
  rw [rowsDefault_exact,decode_complete]
  exact congrArg encode (negatives_map (packOf w).rows)


#print axioms packDefault_exact
#print axioms rawsWord_rep
#print axioms rawsWord_exact
#print axioms negativesWord_rep
#print axioms negativesWord_exact
end ATG.PaperII.BatchRegion2460
