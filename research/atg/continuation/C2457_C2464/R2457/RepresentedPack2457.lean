import FixedPack2457
import WRepRepresented2458

namespace ATG.PaperII.FixedPack2457
open ATG.AdviceNative2431 (Seq represented seed CoreRep core_represented represented_equiv)
open ATG.PaperII.WRepRepresented2458 (wrep_tuple_rep wrep_tuple_decoded_rep)
open ATG.PaperII.NativeRoster2450 (seed_bits_replicate)
open ATG.PaperII.ForwardStages2442 (inputCode)
open ATG.C2438 (markNum)
open PCMKernelClosure
open PCMRecordFields (nth nth_rep nth_encode)
open BatchRuntime2443 (concretePack)
open BatchNativeConflict2449 (pickedRow)
open BatchPhysical2451 (guardStage)
open BatchModel (Raw)
open PCMEnum (Routine)
open PaperI.Native (mark)
open ATG.BinaryPVCut (decodeBits)
open ATG.PaperII.WRepWord2458 (markNum_bits_exact)
open Filter
noncomputable section
set_option maxHeartbeats 1400000

def adapt (w:Raw):Raw:=pairRaw (nth 0 w) (nth 1 w)
theorem adapt_rep:WRep adapt:=PCMPairFull.pair _ _ (nth_rep 0) (nth_rep 1)

theorem adapt_exact (m:Nat)(F:Nat):
    adapt (inputCode ![seed m,F])=input m F.bits:=by
  unfold adapt input inputCode
  change pairRaw (nth 0 (ConePack.encode [(seed m).bits,F.bits]))
    (nth 1 (ConePack.encode [(seed m).bits,F.bits]))=_
  rw [nth_encode,nth_encode]
  · rw [seed_bits_replicate];rfl
  · simp
  · simp

theorem field_marked_rep (U:Ultrafilter Nat) (F:Seq) (hF:represented U F)
    (f:Raw→Raw)(hf:WRep f):
    represented U (fun m=>markNum (f (input m (F m).bits))):=by
  have h := wrep_tuple_rep (n:=2) U (fun w=>f (adapt w))
      (PCMWordCompFull.wordComp f adapt hf adapt_rep) ![seed,F]
      (fun j=>by fin_cases j; exact core_represented U CoreRep.seed; exact hF)
  apply represented_equiv U h
  exact Filter.Eventually.of_forall (fun m=>by
    change markNum (f (input m (F m).bits))=markNum (f (adapt (inputCode ![seed m,F m])))
    rw [adapt_exact])

theorem fixed_stage_represented_fields (r:Routine)(U:Ultrafilter Nat)
    (F:Seq)(hF:represented U F)(raw:Nat→Raw)(i j:Nat)
    (hstage:∀ᶠ m in (U:Filter Nat), (F m).bits=mark (raw m) ∧
      ∃ row,guardStage r m (raw m) (i,j)=some row):
    represented U (fun m=>markNum (pickedRow r raw i j m).witness) ∧
    represented U (fun m=>markNum [(pickedRow r raw i j m).bit]) ∧
    represented U (fun m=>markNum (concretePack j m).receipt):=by
  refine ⟨represented_equiv U (field_marked_rep U F hF _ (selectedWitness_rep j)) ?_,
    represented_equiv U (field_marked_rep U F hF _ (selectedBit_rep j)) ?_,
    represented_equiv U (field_marked_rep U F hF _ (receipt_rep j)) ?_⟩
  · apply hstage.mono
    intro m ⟨he,row,hs⟩
    rw [he,(selected_stage_fields r m i j _ _ hs).1]
    simp [pickedRow,hs]
  · apply hstage.mono
    intro m ⟨he,row,hs⟩
    rw [he,(selected_stage_fields r m i j _ _ hs).2.1]
    simp [pickedRow,hs]
  · apply hstage.mono
    intro m ⟨he,row,hs⟩
    rw [he,(selected_stage_fields r m i j _ _ hs).2.2]

theorem field_decoded_rep (U:Ultrafilter Nat) (F:Seq) (hF:represented U F)
    (f:Raw→Raw)(hf:WRep f):
    represented U (fun m=>decodeBits (f (input m (F m).bits))):=by
  have h := wrep_tuple_decoded_rep (n:=2) U (fun w=>f (adapt w))
      (PCMWordCompFull.wordComp f adapt hf adapt_rep) ![seed,F]
      (fun j=>by fin_cases j; exact core_represented U CoreRep.seed; exact hF)
  apply represented_equiv U h
  exact Filter.Eventually.of_forall (fun m=>by
    change decodeBits (f (input m (F m).bits))=decodeBits (f (adapt (inputCode ![seed m,F m])))
    rw [adapt_exact])

-- The same fixed matching row physically supplies a represented ordinary
-- assignment whenever its actual bit is YES. No residual lemma needed.
theorem fixed_stage_positive (r:Routine)(U:Ultrafilter Nat)
    (F:Seq)(hF:represented U F)(raw:Nat→Raw)(i j:Nat)
    (hstage:∀ᶠ m in (U:Filter Nat), (F m).bits=mark (raw m) ∧
      ∃ row,guardStage r m (raw m) (i,j)=some row ∧ row.bit=true):
    ∃ W:Seq,represented U W ∧
      ∀ᶠ m in (U:Filter Nat),BatchModel.val (F m).bits (W m).bits=true:=by
  let W:=fun m=>decodeBits (selectedWitness j (input m (F m).bits))
  refine ⟨W,field_decoded_rep U F hF _ (selectedWitness_rep j),?_⟩
  apply hstage.mono
  intro m ⟨he,row,hs,hbit⟩
  have hgood:=BatchNativeConflict2449.guarded_stage_sound r m (raw m) (i,j) row hs
  have hV:=hgood.1.2.2.1 row hgood.2.1 hbit
  change BatchModel.val (F m).bits (decodeBits (selectedWitness j (input m (F m).bits))).bits=true
  rw [he,(selected_stage_fields r m i j _ _ hs).1]
  obtain ⟨w,hw,_⟩:=(RawParser.verify_iff _ _).mp hV
  have hbits:(decodeBits row.witness).bits=row.witness:=by
    rw [←hw]
    exact markNum_bits_exact w
  rw [hbits,←hgood.2.2]
  exact hV

#print axioms field_decoded_rep
#print axioms fixed_stage_positive
#print axioms field_marked_rep
#print axioms fixed_stage_represented_fields
end
end ATG.PaperII.FixedPack2457
