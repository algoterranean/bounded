import PaperIICanonicalOneHotNative
import PaperIIPCMRecordMeasuredRule
import PaperIIPCMRankWord
/-! Actual successor-field producer for a variable marked decision
machine. State is obtained by exact rank equality, heads use true
one-hot positions and clipped/unclipped moves, and tape writes splice
the selected genuine two-bit cell. No guessed successor or local
verification predicate substitutes for the emitted data. -/
set_option maxHeartbeats 400000
namespace ATG.PaperII.DynamicRowEmit
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordHeadStep PCMRecordLocal
open PCMRecordSlices PCMRecordLengthOrder PCMRecordTapeStep PCMRecordTapeCells
open PCMWordCompFull PCMRecordCompose SourceNativeBounded
open CanonicalClockNative (U oneHotWord oneHotWord_rep oneHotWord_exact unary_eq)
open ConePack
noncomputable section

def hotCap (w:Word):Word:=predWord (left w)
theorem hotCap_rep:WRep hotCap:=wordComp predWord left predWord_rep PCMLeft.left_rep
def oldPos (w:Word):Word:=U ((left w).findIdx id)
theorem oldPos_rep:WRep oldPos:=wordComp (fun w=>U (w.findIdx id)) left PCMRecordHot.hotIndex_rep PCMLeft.left_rep
def leftPos (w:Word):Word:=predWord (oldPos w)
theorem leftPos_rep:WRep leftPos:=wordComp predWord oldPos predWord_rep oldPos_rep
def rightPos (w:Word):Word:=oldPos w++[true]
theorem rightPos_rep:WRep rightPos:=ProducerClockFields.append_rep _ _ oldPos_rep (ProducerBasic.const_rep [true])
def actionIs (a:Word) (w:Word):Bool:=eqConst a (right w)
theorem actionIs_rep (a:Word):BRep (actionIs a):=PCMBooleanComp.boolComp _ right (eqConst_rep a) PCMRight.right_rep

def movedPos (w:Word):Word:=if actionIs [false,false] w then leftPos w
    else if actionIs [true,false] w then rightPos w else oldPos w
theorem movedPos_rep:WRep movedPos:=
  PCMConditionalWord.ifWord_rep _ _ _ (actionIs_rep _) leftPos_rep
    (PCMConditionalWord.ifWord_rep _ _ _ (actionIs_rep _) rightPos_rep oldPos_rep)
def cappedPos (clip:Bool) (w:Word):Word:=
  if clip then if lenLE movedPos hotCap w then movedPos w else U (hotCap w).length else movedPos w
theorem cappedPos_rep (clip:Bool):WRep (cappedPos clip):=by
  cases clip
  · exact movedPos_rep
  · change WRep (fun w=>if lenLE movedPos hotCap w then movedPos w else U (hotCap w).length)
    exact PCMConditionalWord.ifWord_rep _ _ _ (lenLE_rep _ _ movedPos_rep hotCap_rep)
      movedPos_rep (wordComp _ hotCap ProducerBasic.unary_rep hotCap_rep)
def headMove (clip:Bool) (w:Word):Word:=
  oneHotWord (pairRaw (U (hotCap w).length) (cappedPos clip w))
theorem headMove_rep (clip:Bool):WRep (headMove clip):=
  wordComp oneHotWord _ oneHotWord_rep
    (PCMPairFull.pair _ _ (wordComp _ hotCap ProducerBasic.unary_rep hotCap_rep) (cappedPos_rep clip))

theorem movedPos_exact (N h a:Nat) (hh:h<N+1) (ha:a<3):
    movedPos (pairRaw (oneHot (N+1) h) (beBits 2 a))=U (moveHead h a) :=by
  have ho:oldPos (pairRaw (oneHot (N+1) h) (beBits 2 a))=U h:=by simp [oldPos,left_pair,oneHot_findIdx hh]
  have ha':a=0∨a=1∨a=2:=by omega
  rcases ha' with rfl|rfl|rfl
  · simp [movedPos,actionIs,right_pair,leftPos,oldPos,left_pair,oneHot_findIdx hh,eqConst,show beBits 2 0=[false,false] by decide,
      U,predWord_unary,moveHead]
  · simp [movedPos,actionIs,right_pair,oldPos,left_pair,oneHot_findIdx hh,eqConst,show beBits 2 1=[false,true] by decide,moveHead]
  · simp [movedPos,actionIs,right_pair,rightPos,oldPos,left_pair,oneHot_findIdx hh,eqConst,show beBits 2 2=[true,false] by decide,
      U,List.replicate_add,moveHead,show h+2-1=h+1 by omega]
theorem hotCap_exact (N h a:Nat):
    (hotCap (pairRaw (oneHot (N+1) h) (beBits 2 a))).length=N:=by
  simp [hotCap,left_pair,predWord_tail,oneHot_length]
theorem headMove_exact (clip:Bool) (N h a:Nat) (hh:h<N+1) (ha:a<3):
    headMove clip (pairRaw (oneHot (N+1) h) (beBits 2 a))=
      oneHot (N+1) (if clip then min N (moveHead h a) else moveHead h a) :=by
  let w:=pairRaw (oneHot (N+1) h) (beBits 2 a)
  have hC:(hotCap w).length=N:=hotCap_exact _ _ _
  have hM:movedPos w=U (moveHead h a):=movedPos_exact _ _ _ hh ha
  have he:cappedPos clip w=U (if clip then min N (moveHead h a) else moveHead h a):=by
    cases clip
    · exact hM
    · unfold cappedPos
      by_cases hm:moveHead h a≤N
      · have hc:lenLE movedPos hotCap w=true:=(lenLE_exact _ _ _).mpr (by simp [hM,hC,U,hm])
        simp [hc,hM,Nat.min_eq_right hm]
      · have hc:lenLE movedPos hotCap w=false:=Bool.eq_false_iff.mpr (fun h=>hm (by simpa [hM,hC,U] using (lenLE_exact _ _ _).mp h))
        simp [hc,hC,Nat.min_eq_left (by omega:N≤moveHead h a)]
  rw [headMove,hC,he,oneHotWord_exact]

/-- Three supplied physical fields: head, old flat trits, new trit. -/
def tapeWrite (w:Word):Word:=prefixBefore w++nth 2 w++suffixBefore w
theorem tapeWrite_rep:WRep tapeWrite:=
  ProducerClockFields.append_rep _ _ (ProducerClockFields.append_rep _ _ prefixBefore_rep (nth_rep 2)) suffixBefore_rep

theorem tapeWrite_exact (xs:List Nat) (i a:Nat) (hi:i<xs.length):
    tapeWrite (encode [oneHot xs.length i,flatTrit xs,beBits 2 a])=flatTrit (xs.set i a) :=by
  let w:=encode [oneHot xs.length i,flatTrit xs,beBits 2 a]
  have h0:nth 0 w=oneHot xs.length i:=nth_encode _ _ (by simp)
  have h1:nth 1 w=flatTrit xs:=nth_encode _ _ (by simp)
  have h2:nth 2 w=beBits 2 a:=nth_encode _ _ (by simp)
  have hO:(tapeOffset w).length=2*i:=by
    simp [tapeOffset,tapeIndex,headBits,h0,oneHot_findIdx hi];omega
  have hA:(tapeAfterOffset w).length=2*i+2:=by simp [tapeAfterOffset,hO]
  have hbefore:beforeTape w=flatTrit xs:=h1
  have hpre:prefixBefore w=(flatTrit xs).take (2*i):=by
    rw [prefixBefore,takeBy_exact _ _ _ (by rw [hO,hbefore,flatTrit_length];omega),hO,hbefore]
  have hsuf:suffixBefore w=(flatTrit xs).drop (2*i+2):=by
    rw [suffixBefore,dropBy_exact _ _ _ (by rw [hA,hbefore,flatTrit_length];omega),hA,hbefore]
  change prefixBefore w++nth 2 w++suffixBefore w=_
  rw [hpre,h2,hsuf,flatTrit_set _ _ _ hi]

/-- A candidate unary rank is physically converted to fixed-width
bits and compared with the actual destination. -/
def destMatch (w:Word):Bool:=eqW PCMRankWord.padded right w
theorem destMatch_rep:BRep destMatch:=eqW_rep _ _ (PCMRankWord.padded_rep PCMPermitTableFull.table) PCMRight.right_rep
def stateEmit (w:Word):Word:=boundedMask destMatch left right w
theorem stateEmit_rep:WRep stateEmit:=
  boundedMask_rep _ _ _ destMatch_rep PCMLeft.left_rep PCMRight.right_rep

theorem stateEmit_exact (q old dest:Nat) (hd:dest≤q+1):
    stateEmit (pairRaw (oneHot (q+2) old) (beBits (width q) dest))=oneHot (q+2) dest :=by
  unfold stateEmit
  rw [boundedMask_exact,left_pair,right_pair,oneHot_length]
  unfold oneHot
  apply List.map_congr_left
  intro j hj
  have hq:=width_bound q
  have hJ:j<q+2:=List.mem_range.mp hj
  have hp:j<2^(width q):=by omega
  apply Bool.eq_iff_iff.mpr
  rw [destMatch,eqW_exact,right_pair,PCMRankWord.padded_beBits _ _ (by simp [beBits_length];exact hp),beBits_length]
  constructor
  · intro he
    have hv:=congrArg beValue he
    simp only [List.length_replicate] at hv
    rw [beBits_value _ _ hp,beBits_value _ _ (by omega)] at hv
    exact decide_eq_true hv
  · intro he
    have he':j=dest:=of_decide_eq_true he
    simp [he']

#print axioms headMove_rep
#print axioms headMove_exact
#print axioms tapeWrite_rep
#print axioms tapeWrite_exact
#print axioms stateEmit_rep
#print axioms stateEmit_exact
end
end ATG.PaperII.DynamicRowEmit
