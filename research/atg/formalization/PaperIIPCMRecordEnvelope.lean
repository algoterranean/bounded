import PaperIIPCMRecordEnvelopeBase
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
namespace ATG.PaperII.PCMRecordEnvelope
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordCanonical PCMRecordTransition PCMRecordHeadStep
def localField (k:Kind) (j:Nat):Word→Word :=
  match j with
  | 0=>capFromRank
  | 1=>rankAtNew
  | 2=>selectedRuleEnv k
  | 3=>beforeField 2
  | 4=>afterField 2
  | 5=>nth 2
  | 6=>nth 3
  | j+7=>let i:=j/4
    match j%4 with
    | 0=>beforeField (4+2*i)
    | 1=>afterField (4+2*i)
    | 2=>beforeField (5+2*i)
    | _=>afterField (5+2*i)

theorem localField_rep (k:Kind) (j:Nat):WRep (localField k j) := by
  unfold localField
  split
  · exact capFromRank_rep
  · exact rankAtNew_rep
  · exact selectedRuleEnv_rep _
  · exact beforeField_rep _
  · exact afterField_rep _
  · exact nth_rep _
  · exact nth_rep _
  · split
    · exact beforeField_rep _
    · exact afterField_rep _
    · exact beforeField_rep _
    · exact afterField_rep _

def localRecordFromEnv (k:Kind):Word→Word:=
  packFields (List.ofFn (fun j:Fin (7+4*tapes k)=>localField k j.val))

theorem localRecordFromEnv_rep (k:Kind):WRep (localRecordFromEnv k) := by
  apply packFields_rep
  intro f hf
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hf
  rw [List.getElem_ofFn] at he
  rw [←he]
  exact localField_rep _ _

def frozenCheck (w:Word):Bool:=eqW (nth 0) (nth 1) w && eqW (nth 2) (nth 3) w

theorem frozenCheck_rep : BRep frozenCheck :=
  PCMConjunctionFull.conjunction _ _ (eqW_rep _ _ (nth_rep 0) (nth_rep 1)) (eqW_rep _ _ (nth_rep 2) (nth_rep 3))

def liveCheck (k:Kind) (w:Word):Bool:=selectedStepCheck k (localRecordFromEnv k w)

theorem liveCheck_rep (k:Kind):BRep (liveCheck k) :=
  PCMBooleanComp.boolComp (selectedStepCheck k) (localRecordFromEnv k) (selectedStepCheck_rep k) (localRecordFromEnv_rep k)

def stepEnvelopeCheck (k:Kind) (w:Word):Bool:=
  arity 5 w && ((liveState w && liveCheck k w) || (!liveState w && frozenCheck w))

theorem stepEnvelopeCheck_rep (k:Kind):BRep (stepEnvelopeCheck k) :=
  PCMConjunctionFull.conjunction _ _ (arity_rep _)
    (PCMBooleanClosure.disjunction _ _
      (PCMConjunctionFull.conjunction _ _ liveState_rep (liveCheck_rep _))
      (PCMConjunctionFull.conjunction _ _ (PCMBooleanClosure.complement _ liveState_rep) frozenCheck_rep))

end ATG.PaperII.PCMRecordEnvelope

#print axioms ATG.PaperII.PCMRecordEnvelope.localField_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.localRecordFromEnv_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.frozenCheck_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.liveCheck_rep
#print axioms ATG.PaperII.PCMRecordEnvelope.stepEnvelopeCheck_rep
