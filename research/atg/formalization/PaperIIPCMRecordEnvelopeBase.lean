import PaperIIPCMRecordMeasuredRule
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
namespace ATG.PaperII.PCMRecordEnvelope
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordHot PCMRecordSlices PCMRecordHeadStep
open PCMRecordTapeCells PCMRecordCompose PCMRecordCanonical PCMRecordTransition
open PCMRecordSelection PCMRecordMeasuredRule PCMIndexFull ConePack

/-- Physical envelope: before/after measured row records, before/after
unpadded outputs, genuine rank rows. No ordinal or selected row supplied. -/
def envelope (k:Kind) (q T:Nat) (F:Word) (table:List Word) (c d:Config):Word :=
  encode [measurementRecord k q T F c table,measurementRecord k q T F d table,c.output,d.output,encode (rankRows q)]

def beforeField (j:Nat) (w:Word):Word:=nth j (nth 0 w)
def afterField (j:Nat) (w:Word):Word:=nth j (nth 1 w)

theorem beforeField_rep (j:Nat):WRep (beforeField j) := compose_nth_rep j 0
theorem afterField_rep (j:Nat):WRep (afterField j) := compose_nth_rep j 1

def oldState (w:Word):Word:=beforeField 1 w

def oldStateIndex (w:Word):Word:=hotUnary (oldState w)

theorem oldStateIndex_rep : WRep oldStateIndex :=
  PCMWordCompFull.wordComp hotUnary oldState hotIndex_rep (beforeField_rep 1)

def oldPlus (j:Nat) (w:Word):Word:=oldStateIndex w++List.replicate j true

theorem oldPlus_rep (j:Nat):WRep (oldPlus j) :=
  ProducerClockFields.append_rep _ _ oldStateIndex_rep (ProducerBasic.const_rep _)

def oldWidthWord (w:Word):Word:=oldState w

/-- On a well-shaped state of width q+2, live iff the actual hot index
is neither q nor q+1. No guessed index used. -/
def liveState (w:Word):Bool:=
  !(PCMRecordTapeStep.lengthW (oldPlus 1) oldWidthWord w) &&
  !(PCMRecordTapeStep.lengthW (oldPlus 2) oldWidthWord w)

theorem liveState_rep : BRep liveState :=
  PCMConjunctionFull.conjunction _ _
    (PCMBooleanClosure.complement _ (PCMRecordTapeStep.lengthW_rep _ _ (oldPlus_rep 1) (beforeField_rep 1)))
    (PCMBooleanClosure.complement _ (PCMRecordTapeStep.lengthW_rep _ _ (oldPlus_rep 2) (beforeField_rep 1)))

def capIndex (w:Word):Word:=predWord (oldState w)

theorem capIndex_rep : WRep capIndex :=
  PCMWordCompFull.wordComp predWord oldState predWord_rep (beforeField_rep 1)

def capFromRank (w:Word):Word:=lookup (pairRaw (capIndex w) (nth 4 w))

theorem capFromRank_rep : WRep capFromRank :=
  PCMWordCompFull.wordComp lookup (fun w=>pairRaw (capIndex w) (nth 4 w)) lookup_rep (PCMPairFull.pair _ _ capIndex_rep (nth_rep 4))

def rankAtNew (w:Word):Word:=rankAt (pairRaw (afterField 1 w) (nth 4 w))

theorem rankAtNew_rep : WRep rankAtNew :=
  PCMWordCompFull.wordComp rankAt (fun w=>pairRaw (afterField 1 w) (nth 4 w)) rankAt_rep (PCMPairFull.pair _ _ (afterField_rep 1) (nth_rep 4))

def selectedRuleEnv (k:Kind) (w:Word):Word:=measuredRule k (nth 0 w)

theorem selectedRuleEnv_rep (k:Kind):WRep (selectedRuleEnv k) :=
  PCMWordCompFull.wordComp (measuredRule k) (nth 0) (measuredRule_rep k) (nth_rep 0)

end ATG.PaperII.PCMRecordEnvelope

#print axioms ATG.PaperII.PCMRecordEnvelope.beforeField_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.afterField_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.oldStateIndex_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.oldPlus_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.liveState_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.capIndex_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.capFromRank_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.rankAtNew_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.selectedRuleEnv_rep
