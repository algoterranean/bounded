import PaperIIPCMRecordSlices
import PaperIIPCMRecordHot
import PaperIIPCMRecordLocal
import PaperIIPCMRecordCodeRow
import PaperIIPCMRecordTapeStep
set_option maxHeartbeats 1200000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordOutputShape
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot
open PCMRecordCodeRow PCMRecordSlices PCMRecordHeadStep PCMRecordTapeStep ConePack

/-- Input is a raw pair of the supplied unary T+1 width and encoded
two-field output record [one-hot length, zero-padded physical bits].
The native prefix reader uses the actual hot index, not a claimed length. -/
def outLengthField (w:Word):Word:=nth 0 (right w)
def outBitsField (w:Word):Word:=nth 1 (right w)

theorem outLengthField_rep : WRep outLengthField :=
  PCMWordCompFull.wordComp (nth 0) right (nth_rep 0) PCMRight.right_rep
theorem outBitsField_rep : WRep outBitsField :=
  PCMWordCompFull.wordComp (nth 1) right (nth_rep 1) PCMRight.right_rep

def outIndex (w:Word):Word:=List.replicate ((outLengthField w).findIdx id) true

theorem outIndex_rep : WRep outIndex :=
  PCMWordCompFull.wordComp _ outLengthField hotIndex_rep outLengthField_rep

def outPayload : Word→Word:=takeBy outIndex outBitsField
def outTail : Word→Word:=dropBy outIndex outBitsField

theorem outPayload_rep : WRep outPayload := takeBy_rep _ _ outIndex_rep outBitsField_rep
theorem outTail_rep : WRep outTail := dropBy_rep _ _ outIndex_rep outBitsField_rep

def zeroWord (w:Word):Bool:=hotShape (true::w)

theorem zeroWord_rep : BRep zeroWord :=
  PCMBooleanComp.boolComp hotShape (fun w=>[true]++w) hotShape_rep
    (ProducerClockFields.append_rep _ _ (ProducerBasic.const_rep _) PCMIdentity.identity_rep)

theorem zeroWord_exact (w:Word):zeroWord w=true ↔ w=List.replicate w.length false := by
  unfold zeroWord hotShape canonical
  rw [bits_prefix,bits_suffix]
  have hi:(true::w).findIdx id=0:=rfl
  rw [hi]
  simp only [List.replicate_zero,List.nil_append,List.length_cons,Nat.sub_zero,Nat.add_sub_cancel,
    beq_iff_eq,List.singleton_append,List.cons.injEq,true_and]
  exact eq_comm

def outputShape (w:Word):Bool :=
  arity 2 (right w) &&
  hotField (pairRaw (left w) (outLengthField w)) &&
  lengthW left outBitsField w &&
  zeroWord (outTail w)

theorem outputShape_rep : BRep outputShape := by
  have ha:=PCMBooleanComp.boolComp _ right (arity_rep 2) PCMRight.right_rep
  have hh:=PCMBooleanComp.boolComp hotField _ hotField_rep
    (PCMPairFull.pair _ _ PCMLeft.left_rep outLengthField_rep)
  have hl:=lengthW_rep _ _ PCMLeft.left_rep outBitsField_rep
  have hz:=PCMBooleanComp.boolComp zeroWord outTail zeroWord_rep outTail_rep
  exact PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _ ha hh) hl) hz

theorem output_fields (u h b:Word):
    left (pairRaw u (encode [h,b]))=u ∧
    outLengthField (pairRaw u (encode [h,b]))=h ∧
    outBitsField (pairRaw u (encode [h,b]))=b := by
  simp only [outLengthField,outBitsField,left_pair,right_pair]
  exact ⟨trivial,nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩

theorem output_index (u h b:Word) (l:Nat) (hh:decodeHot u.length h=some l):
    outIndex (pairRaw u (encode [h,b]))=List.replicate l true := by
  obtain ⟨hl,he⟩:=decodeHot_exact.mp hh
  unfold outIndex
  rw [(output_fields u h b).2.1,he,oneHot_findIdx hl]

theorem output_payload_exact (u h b:Word) (l:Nat) (hh:decodeHot u.length h=some l) (hb:b.length=u.length):
    outPayload (pairRaw u (encode [h,b]))=b.take l := by
  have hi:l<u.length:=(decodeHot_exact.mp hh).1
  unfold outPayload
  rw [takeBy_exact _ _ _ (by rw [output_index _ _ _ _ hh,(output_fields u h b).2.2,List.length_replicate,hb];omega),
    output_index _ _ _ _ hh,(output_fields u h b).2.2,List.length_replicate]

theorem output_tail_exact (u h b:Word) (l:Nat) (hh:decodeHot u.length h=some l) (hb:b.length=u.length):
    outTail (pairRaw u (encode [h,b]))=b.drop l := by
  have hi:l<u.length:=(decodeHot_exact.mp hh).1
  unfold outTail
  rw [dropBy_exact _ _ _ (by rw [output_index _ _ _ _ hh,(output_fields u h b).2.2,List.length_replicate,hb];omega),
    output_index _ _ _ _ hh,(output_fields u h b).2.2,List.length_replicate]

theorem outputShape_exact (u h b:Word):
    outputShape (pairRaw u (encode [h,b]))=true ↔
      ∃ l,decodeHot u.length h=some l ∧ b.length=u.length ∧
        b=b.take l++List.replicate (u.length-l) false := by
  unfold outputShape
  have h2:arity 2 (encode [h,b])=true:=(arity_encode_exact _ _).mpr rfl
  obtain ⟨hf,hh,hb⟩:=output_fields u h b
  rw [right_pair,h2,hf,hh,hotField_exact]
  simp only [Bool.and_eq_true,true_and,lengthW_exact,hf,hb]
  constructor
  · rintro ⟨⟨hd,hlen⟩,ht⟩
    obtain ⟨l,hl⟩:=Option.isSome_iff_exists.mp hd
    have hlen':b.length=u.length:=hlen.symm
    rw [zeroWord_exact,output_tail_exact _ _ _ _ hl hlen',List.length_drop,hlen'] at ht
    have he: b.take l++b.drop l=b:=List.take_append_drop _ _
    rw [ht] at he
    exact ⟨l,hl,hlen',he.symm⟩
  · rintro ⟨l,hl,hlen,he⟩
    refine ⟨⟨by rw [hl];rfl,hlen.symm⟩,?_⟩
    rw [zeroWord_exact,output_tail_exact _ _ _ _ hl hlen,List.length_drop,hlen]
    have hb:l≤b.length:=by have :=(decodeHot_exact.mp hl).1;omega
    conv_lhs=>rw [he]
    rw [List.drop_append]
    simp [List.length_take,Nat.min_eq_left hb]

end ATG.PaperII.PCMRecordOutputShape

#print axioms ATG.PaperII.PCMRecordOutputShape.outLengthField_rep
#print axioms ATG.PaperII.PCMRecordOutputShape.outBitsField_rep
#print axioms ATG.PaperII.PCMRecordOutputShape.outIndex_rep
#print axioms ATG.PaperII.PCMRecordOutputShape.outPayload_rep
#print axioms ATG.PaperII.PCMRecordOutputShape.outTail_rep
#print axioms ATG.PaperII.PCMRecordOutputShape.zeroWord_rep
#print axioms ATG.PaperII.PCMRecordOutputShape.zeroWord_exact
#print axioms ATG.PaperII.PCMRecordOutputShape.outputShape_rep
#print axioms ATG.PaperII.PCMRecordOutputShape.output_fields
#print axioms ATG.PaperII.PCMRecordOutputShape.output_index
#print axioms ATG.PaperII.PCMRecordOutputShape.output_payload_exact
#print axioms ATG.PaperII.PCMRecordOutputShape.output_tail_exact
#print axioms ATG.PaperII.PCMRecordOutputShape.outputShape_exact
