import PaperIIPCMRecordTapeExact
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMRecordCompose
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot
open PCMRecordCodeRow PCMRecordSlices PCMRecordHeadStep PCMRecordTapeStep ConePack

/-- Construct a fixed list of actual native computed fields, with the actual
ConePack marker and framing. No dynamic list evaluator is assumed. -/
def packFields (L:List (Word→Word)) (w:Word):Word:=encode (L.map fun f=>f w)

theorem packFields_rep (L:List (Word→Word)) (h:∀ f∈L,WRep f):WRep (packFields L) := by
  induction L with
  | nil=>exact ProducerBasic.const_rep [true]
  | cons f fs ih=>
    have hf:=h f (by simp)
    have hg:=ih (fun g hm=>h g (by simp [hm]))
    have hp:=PCMPairFull.pair _ _ hf hg
    have hh:=PCMWordCompFull.wordComp _ _ PCMMarker.marker_rep hp
    simpa [packFields,encode,mark_pairRaw] using hh

def allChecks (L:List (Word→Bool)) (w:Word):Bool:=L.all fun f=>f w

theorem allChecks_rep (L:List (Word→Bool)) (h:∀ f∈L,BRep f):BRep (allChecks L) := by
  induction L with
  | nil=>
    have h0:=PCMBooleanComp.boolComp _ (fun _=>[]) (eqConst_rep []) (ProducerBasic.const_rep [])
    simpa [allChecks,eqConst] using h0
  | cons f fs ih=>exact PCMConjunctionFull.conjunction _ _ (h f (by simp)) (ih (fun g hm=>h g (by simp [hm])))

theorem allChecks_exact (L:List (Word→Bool)) (w:Word) :
    allChecks L w=true ↔ ∀ f∈L,f w=true := by simp [allChecks,List.all_eq_true]

theorem compose_nth_rep (i j:Nat):WRep (fun w=>nth i (nth j w)) :=
  PCMWordCompFull.wordComp _ _ (nth_rep i) (nth_rep j)

def outputCheck (k:Kind) (w:Word):Bool:=
  arity 3 w &&
    (if k=.search then
      ((eqConst [false,false] (nth 2 w)) && eqW (nth 0) (nth 1) w) ||
      ((eqConst [false,true] (nth 2 w)) && eqW (fun w=>nth 0 w++[false]) (nth 1) w) ||
      ((eqConst [true,false] (nth 2 w)) && eqW (fun w=>nth 0 w++[true]) (nth 1) w)
     else tritShape (nth 2 w) && eqW (nth 0) (nth 1) w)

theorem outputCheck_rep (k:Kind):BRep (outputCheck k) := by
  have ar:=arity_rep 3
  have ht:=PCMBooleanComp.boolComp _ _ tritShape_rep (nth_rep 2)
  have hE:=eqW_rep _ _ (nth_rep 0) (nth_rep 1)
  have hA (b:Word):BRep (fun w=>eqConst b (nth 2 w)):=
    PCMBooleanComp.boolComp _ _ (eqConst_rep b) (nth_rep 2)
  have hB (b:Bool):BRep (fun w=>eqW (fun w=>nth 0 w++[b]) (nth 1) w):=
    eqW_rep _ _ (ProducerClockFields.append_rep _ _ (nth_rep 0) (ProducerBasic.const_rep [b])) (nth_rep 1)
  cases k
  · exact PCMConjunctionFull.conjunction _ _ ar
      (PCMBooleanClosure.disjunction _ _
        (PCMBooleanClosure.disjunction _ _
          (PCMConjunctionFull.conjunction _ _ (hA [false,false]) hE)
          (PCMConjunctionFull.conjunction _ _ (hA [false,true]) (hB false)))
        (PCMConjunctionFull.conjunction _ _ (hA [true,false]) (hB true)))
  · exact PCMConjunctionFull.conjunction _ _ ar (PCMConjunctionFull.conjunction _ _ ht hE)

theorem outputCheck_exact (k:Kind) (old new:Word) (a:Nat) (ha:a<3) :
    outputCheck k (encode [old,new,beBits 2 a])=true ↔ new=old++appendAction k a := by
  have h0:nth 0 (encode [old,new,beBits 2 a])=old:=nth_encode _ _ (by simp)
  have h1:nth 1 (encode [old,new,beBits 2 a])=new:=nth_encode _ _ (by simp)
  have h2:nth 2 (encode [old,new,beBits 2 a])=beBits 2 a:=nth_encode _ _ (by simp)
  have hA:arity 3 (encode [old,new,beBits 2 a])=true:=(arity_encode_exact _ _).mpr rfl
  have ht:tritShape (beBits 2 a)=true:=by rw [tritShape_exact,decodeTrit_encode _ ha];rfl
  have hc:a=0∨a=1∨a=2:=by omega
  cases k <;> rcases hc with he|he|he <;> subst a <;>
    simp only [outputCheck,hA,h0,h1,h2,eqConst,eqW,eqPair,left_pair,right_pair,appendAction,ht] <;>
    simp [show beBits 2 0=[false,false] by decide,show beBits 2 1=[false,true] by decide,
      show beBits 2 2=[true,false] by decide] <;> exact eq_comm

/-- Native local record, with rank-cap and the rank-row selected at the
new state already supplied. Ordered fields:
cap, rank-at-new-state, selected code row, old/new input heads,
old/new unpadded output, then old head/new head/old cells/new cells per tape. -/
def selectedAction (a:Nat) (w:Word):Word:=nth (a+1) (nth 2 w)
def inputHeadRecord (k:Kind) := packFields [nth 3,nth 4,selectedAction (tapes k)]
def outputActionField (k:Kind) : Word→Word :=
  if k=.search then selectedAction (2*tapes k+1) else fun _=>[false,false]
def outputRecord (k:Kind) := packFields [nth 5,nth 6,outputActionField k]
def workHeadRecord (k:Kind) (i:Nat) :=
  packFields [nth (7+4*i),nth (8+4*i),selectedAction (tapes k+1+i)]
def workTapeRecord (i:Nat) :=
  packFields [nth (7+4*i),nth (9+4*i),nth (10+4*i),selectedAction i]

theorem selectedAction_rep (a:Nat):WRep (selectedAction a) := compose_nth_rep _ _

theorem inputHeadRecord_rep (k:Kind):WRep (inputHeadRecord k) := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact nth_rep _
  · exact nth_rep _
  · exact selectedAction_rep _

theorem outputActionField_rep (k:Kind):WRep (outputActionField k) := by
  cases k
  · exact selectedAction_rep _
  · exact ProducerBasic.const_rep [false,false]

theorem outputRecord_rep (k:Kind):WRep (outputRecord k) := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact nth_rep _
  · exact nth_rep _
  · exact outputActionField_rep k

theorem workHeadRecord_rep (k:Kind) (i:Nat):WRep (workHeadRecord k i) := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact nth_rep _
  · exact nth_rep _
  · exact selectedAction_rep _

theorem workTapeRecord_rep (i:Nat):WRep (workTapeRecord i) := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact nth_rep _
  · exact nth_rep _
  · exact nth_rep _
  · exact selectedAction_rep _

def perTape (k:Kind) (i:Nat) (w:Word):Bool:=
  headStepCheck false (workHeadRecord k i w) && tapeStepCheck (workTapeRecord i w)

theorem perTape_rep (k:Kind) (i:Nat):BRep (perTape k i) :=
  PCMConjunctionFull.conjunction _ _
    (PCMBooleanComp.boolComp _ _ (headStepCheck_rep false) (workHeadRecord_rep k i))
    (PCMBooleanComp.boolComp _ _ tapeStepCheck_rep (workTapeRecord_rep i))

def selectedStepCheck (k:Kind) (w:Word):Bool:=
  arity (7+4*tapes k) w &&
  codeRowCheck k (pairRaw (nth 0 w) (nth 2 w)) &&
  eqW (nth 1) (fun w=>nth 0 (nth 2 w)) w &&
  headStepCheck true (inputHeadRecord k w) &&
  outputCheck k (outputRecord k w) &&
  allChecks ((List.range (tapes k)).map (perTape k)) w

theorem selectedStepCheck_rep (k:Kind):BRep (selectedStepCheck k) := by
  have hc:=PCMBooleanComp.boolComp _ _ (codeRowCheck_rep k) (PCMPairFull.pair _ _ (nth_rep 0) (nth_rep 2))
  have he:=eqW_rep _ _ (nth_rep 1) (compose_nth_rep 0 2)
  have hI:=PCMBooleanComp.boolComp _ _ (headStepCheck_rep true) (inputHeadRecord_rep k)
  have hO:=PCMBooleanComp.boolComp _ _ (outputCheck_rep k) (outputRecord_rep k)
  have hT: BRep (allChecks ((List.range (tapes k)).map (perTape k))):=by
    apply allChecks_rep
    intro f hf
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hf
    exact perTape_rep k i
  exact PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _
        (PCMConjunctionFull.conjunction _ _
          (PCMConjunctionFull.conjunction _ _ (arity_rep _) hc) he) hI) hO) hT

theorem selectedStepCheck_exact (k:Kind) (w:Word) :
    selectedStepCheck k w=true ↔
    arity (7+4*tapes k) w=true ∧
    codeRowCheck k (pairRaw (nth 0 w) (nth 2 w))=true ∧
    nth 1 w=nth 0 (nth 2 w) ∧
    headStepCheck true (inputHeadRecord k w)=true ∧
    outputCheck k (outputRecord k w)=true ∧
    ∀ i<tapes k,
      headStepCheck false (workHeadRecord k i w)=true ∧ tapeStepCheck (workTapeRecord i w)=true := by
  simp [selectedStepCheck,allChecks,List.all_eq_true,eqW_exact,Bool.and_eq_true,and_assoc,perTape]

end ATG.PaperII.PCMRecordCompose

#print axioms ATG.PaperII.PCMRecordCompose.packFields_rep
#print axioms ATG.PaperII.PCMRecordCompose.allChecks_rep
#print axioms ATG.PaperII.PCMRecordCompose.allChecks_exact
#print axioms ATG.PaperII.PCMRecordCompose.compose_nth_rep
#print axioms ATG.PaperII.PCMRecordCompose.outputCheck_rep
#print axioms ATG.PaperII.PCMRecordCompose.outputCheck_exact
#print axioms ATG.PaperII.PCMRecordCompose.selectedAction_rep
#print axioms ATG.PaperII.PCMRecordCompose.inputHeadRecord_rep
#print axioms ATG.PaperII.PCMRecordCompose.outputActionField_rep
#print axioms ATG.PaperII.PCMRecordCompose.outputRecord_rep
#print axioms ATG.PaperII.PCMRecordCompose.workHeadRecord_rep
#print axioms ATG.PaperII.PCMRecordCompose.workTapeRecord_rep
#print axioms ATG.PaperII.PCMRecordCompose.perTape_rep
#print axioms ATG.PaperII.PCMRecordCompose.selectedStepCheck_rep
#print axioms ATG.PaperII.PCMRecordCompose.selectedStepCheck_exact
