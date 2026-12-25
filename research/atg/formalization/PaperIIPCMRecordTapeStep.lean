import PaperIIPCMRecordSlices
import PaperIIPCMRecordHeadStep

set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySimpa false
set_option linter.unusedSimpArgs false
set_option linter.unusedTactic false
namespace ATG.PaperII.PCMRecordTapeStep
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot
open PCMRecordCodeRow PCMRecordSlices PCMRecordHeadStep ConePack

def headBits : Word→Word := nth 0
def beforeTape : Word→Word := nth 1
def afterTape : Word→Word := nth 2
def writeBits : Word→Word := nth 3

def tapeIndex (w:Word):Word:=List.replicate ((headBits w).findIdx id) true
def tapeOffset (w:Word):Word:=tapeIndex w++tapeIndex w
def tapeAfterOffset (w:Word):Word:=tapeOffset w++[true,true]
def tapeWidth (w:Word):Word:=headBits w++headBits w

theorem tapeIndex_rep : WRep tapeIndex :=
  PCMWordCompFull.wordComp (fun w=>List.replicate (w.findIdx id) true) (nth 0) hotIndex_rep (nth_rep 0)
theorem tapeOffset_rep : WRep tapeOffset :=
  ProducerClockFields.append_rep _ _ tapeIndex_rep tapeIndex_rep
theorem tapeAfterOffset_rep : WRep tapeAfterOffset :=
  ProducerClockFields.append_rep _ _ tapeOffset_rep (ProducerBasic.const_rep [true,true])
theorem tapeWidth_rep : WRep tapeWidth :=
  ProducerClockFields.append_rep _ _ (nth_rep 0) (nth_rep 0)

def lengthW (f g:Word→Word) (w:Word):Bool:=lengthEq (pairRaw (f w) (g w))
theorem lengthW_rep (f g:Word→Word) (hf:WRep f) (hg:WRep g):BRep (lengthW f g) :=
  PCMBooleanComp.boolComp lengthEq (fun w=>pairRaw (f w) (g w)) lengthEq_rep
    (PCMPairFull.pair f g hf hg)
theorem lengthW_exact (f g:Word→Word) (w:Word):
    lengthW f g w=true ↔ (f w).length=(g w).length := by
  simp [lengthW,lengthEq,left_pair,right_pair]

def prefixBefore := takeBy tapeOffset beforeTape
def prefixAfter := takeBy tapeOffset afterTape
def suffixBefore := dropBy tapeAfterOffset beforeTape
def suffixAfter := dropBy tapeAfterOffset afterTape
def selectedAfter := takeBy (fun _=>[true,true]) (dropBy tapeOffset afterTape)

theorem prefixBefore_rep : WRep prefixBefore := takeBy_rep _ _ tapeOffset_rep (nth_rep 1)
theorem prefixAfter_rep : WRep prefixAfter := takeBy_rep _ _ tapeOffset_rep (nth_rep 2)
theorem suffixBefore_rep : WRep suffixBefore := dropBy_rep _ _ tapeAfterOffset_rep (nth_rep 1)
theorem suffixAfter_rep : WRep suffixAfter := dropBy_rep _ _ tapeAfterOffset_rep (nth_rep 2)
theorem selectedAfter_rep : WRep selectedAfter :=
  takeBy_rep _ _ (ProducerBasic.const_rep _) (dropBy_rep _ _ tapeOffset_rep (nth_rep 2))

/-- Exact local tape update on physically encoded two-bit trit arrays.
Every nonselected bit is compared via prefix and suffix equality, not
a claimed digest. Caller may compose with row-wide trit validity. -/
def tapeStepCheck (w:Word):Bool:=
  arity 4 w && hotShape (headBits w) && tritShape (writeBits w) &&
  lengthW tapeWidth beforeTape w && lengthW tapeWidth afterTape w &&
  eqW prefixBefore prefixAfter w && eqW suffixBefore suffixAfter w &&
  eqW selectedAfter writeBits w

theorem tapeStepCheck_rep : BRep tapeStepCheck := by
  have h1:=arity_rep 4
  have h2:=PCMBooleanComp.boolComp hotShape (nth 0) hotShape_rep (nth_rep 0)
  have h3:=PCMBooleanComp.boolComp tritShape (nth 3) tritShape_rep (nth_rep 3)
  have h4:=lengthW_rep _ _ tapeWidth_rep (nth_rep 1)
  have h5:=lengthW_rep _ _ tapeWidth_rep (nth_rep 2)
  have h6:=eqW_rep _ _ prefixBefore_rep prefixAfter_rep
  have h7:=eqW_rep _ _ suffixBefore_rep suffixAfter_rep
  have h8:=eqW_rep _ _ selectedAfter_rep (nth_rep 3)
  exact PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _
        (PCMConjunctionFull.conjunction _ _
          (PCMConjunctionFull.conjunction _ _
            (PCMConjunctionFull.conjunction _ _
              (PCMConjunctionFull.conjunction _ _ h1 h2) h3) h4) h5) h6) h7) h8

theorem tapeFields (head old new write:Word):
    headBits (encode [head,old,new,write])=head ∧
    beforeTape (encode [head,old,new,write])=old ∧
    afterTape (encode [head,old,new,write])=new ∧
    writeBits (encode [head,old,new,write])=write :=
  ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩

theorem tapeStepCheck_exact_valid (head old new write:Word) {h a:Nat}
    (hh:decodeHot head.length head=some h) (ha:decodeTrit write=some a)
    (ho:old.length=2*head.length) (hn:new.length=2*head.length) :
    tapeStepCheck (encode [head,old,new,write])=true ↔
      new=old.take (2*h)++write++old.drop (2*h+2) := by
  have hbound: h<head.length:=(decodeHot_exact.mp hh).1
  have hfind:head.findIdx id=h:=by rw [(decodeHot_exact.mp hh).2,oneHot_findIdx hbound]
  let w:=encode [head,old,new,write]
  obtain ⟨hf,hof,hnf,hwf⟩:=tapeFields head old new write
  have hw:(tapeWidth w).length=2*head.length:=by simp [tapeWidth,w,hf];omega
  have hi:(tapeOffset w).length=2*h:=by simp [tapeOffset,tapeIndex,w,hf,hfind];omega
  have hj:(tapeAfterOffset w).length=2*h+2:=by simp [tapeAfterOffset,hi]
  have hpreO:prefixBefore w=old.take (2*h):=by
    rw [prefixBefore,takeBy_exact _ _ _ (by rw [hi];change _≤(beforeTape w).length;rw [hof];omega),hof,hi]
  have hpreN:prefixAfter w=new.take (2*h):=by
    rw [prefixAfter,takeBy_exact _ _ _ (by rw [hi];change _≤(afterTape w).length;rw [hnf];omega),hnf,hi]
  have hpostO:suffixBefore w=old.drop (2*h+2):=by
    rw [suffixBefore,dropBy_exact _ _ _ (by rw [hj];change _≤(beforeTape w).length;rw [hof];omega),hof,hj]
  have hpostN:suffixAfter w=new.drop (2*h+2):=by
    rw [suffixAfter,dropBy_exact _ _ _ (by rw [hj];change _≤(afterTape w).length;rw [hnf];omega),hnf,hj]
  have hdrop:dropBy tapeOffset afterTape w=new.drop (2*h):=by
    rw [dropBy_exact _ _ _ (by rw [hi];change _≤(afterTape w).length;rw [hnf];omega),hnf,hi]
  have hsel:selectedAfter w=(new.drop (2*h)).take 2:=by
    rw [selectedAfter,takeBy_exact _ _ _ (by rw [hdrop];simp;omega),hdrop]
    rfl
  have hwrite:write.length=2:=by
    rcases decodeTrit_cases ha with ⟨_,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩ <;> rfl
  have hhot:hotShape (headBits w)=true:=(hotShape_exact _).mpr (by simpa [w,hf,hh])
  have ht:tritShape (writeBits w)=true:=by rw [hwf,tritShape_exact,ha];rfl
  change tapeStepCheck w=true ↔ _
  unfold tapeStepCheck
  simp only [Bool.and_eq_true,lengthW_exact,eqW_exact,hw,ho,hn,hof,hnf,hwf,hpreO,hpreN,hpostO,hpostN,hsel,w,
    arity_encode_exact,List.length_cons,List.length_nil,hhot,ht,true_and]
  -- Use the same fixed-length split both directions.
  constructor
  · rintro ⟨⟨⟨⟨⟨_,_⟩,_⟩,hp⟩,hs⟩,hc⟩
    have he:(new.take (2*h))++((new.drop (2*h)).take 2)++new.drop (2*h+2)=new:=by
      rw [List.append_assoc,←List.drop_drop,List.take_append_drop,List.take_append_drop]
    rw [←hp,←hs,hc] at he
    exact he.symm
  · intro H
    have hp:2*h≤old.length:=by omega
    have hwid:2*h+2≤old.length:=by omega
    have hpreLen:(old.take (2*h)).length=2*h:=by simp [Nat.min_eq_left hp]
    have hpN:new.take (2*h)=old.take (2*h):=by
      rw [H,List.append_assoc,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
    have hdropN:new.drop (2*h)=write++old.drop (2*h+2):=by
      rw [H,List.append_assoc,List.drop_append_of_le_length (by omega),List.drop_of_length_le (by omega)]
      simp
    have hselN:(new.drop (2*h)).take 2=write:=by
      rw [hdropN,List.take_append_of_le_length (by omega),List.take_of_length_le (by omega)]
    have hsN:new.drop (2*h+2)=old.drop (2*h+2):=by
      rw [←List.drop_drop,hdropN,List.drop_append_of_le_length (by omega),List.drop_of_length_le (by omega)]
      simp
    simp [hhot,ht,ho,hn,hpN,hselN,hsN,hf,hof,hnf,hwf,hw]
    simpa [w,hwf] using ht

end ATG.PaperII.PCMRecordTapeStep

#print axioms ATG.PaperII.PCMRecordTapeStep.tapeIndex_rep
#print axioms ATG.PaperII.PCMRecordTapeStep.tapeOffset_rep
#print axioms ATG.PaperII.PCMRecordTapeStep.tapeAfterOffset_rep
#print axioms ATG.PaperII.PCMRecordTapeStep.tapeWidth_rep
#print axioms ATG.PaperII.PCMRecordTapeStep.lengthW_rep
#print axioms ATG.PaperII.PCMRecordTapeStep.lengthW_exact
#print axioms ATG.PaperII.PCMRecordTapeStep.prefixBefore_rep
#print axioms ATG.PaperII.PCMRecordTapeStep.prefixAfter_rep
#print axioms ATG.PaperII.PCMRecordTapeStep.suffixBefore_rep
#print axioms ATG.PaperII.PCMRecordTapeStep.suffixAfter_rep
#print axioms ATG.PaperII.PCMRecordTapeStep.selectedAfter_rep
#print axioms ATG.PaperII.PCMRecordTapeStep.tapeStepCheck_rep
#print axioms ATG.PaperII.PCMRecordTapeStep.tapeFields
#print axioms ATG.PaperII.PCMRecordTapeStep.tapeStepCheck_exact_valid
