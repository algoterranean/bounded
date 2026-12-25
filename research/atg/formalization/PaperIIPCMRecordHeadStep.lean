import PaperIIPCMRecordCodeRow

set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMRecordHeadStep
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot PCMRecordCodeRow ConePack

def eqW (f g:Word→Word) (w:Word) : Bool:=eqPair (pairRaw (f w) (g w))

theorem eqW_rep (f g:Word→Word) (hf:WRep f) (hg:WRep g) : BRep (eqW f g) :=
  PCMBooleanComp.boolComp eqPair (fun w=>pairRaw (f w) (g w)) PCMEquality.eq_rep (PCMPairFull.pair f g hf hg)

theorem eqW_exact (f g:Word→Word) (w:Word) : eqW f g w=true ↔ f w=g w := by
  simp [eqW,eqPair,left_pair,right_pair]

def predWord (w:Word):Word:=right ([true,false]++w)

theorem predWord_tail (w:Word) : predWord w=w.tail := by
  cases w with
  | nil=>
    unfold predWord
    rw [PCMRight.right_semantics]
    decide
  | cons b w=>
    have h:[true,false]++b::w=pairRaw [b] w:=by
      simp [pairRaw,RawParser.pairEncode,unmark]
    rw [predWord,h,right_pair]
    rfl

theorem predWord_rep : WRep predWord :=
  PCMWordCompFull.wordComp right (fun w=>[true,false]++w) PCMRight.right_rep
    (ProducerClockFields.append_rep _ _ (ProducerBasic.const_rep [true,false]) PCMIdentity.identity_rep)

theorem predWord_unary (n:Nat) : predWord (List.replicate n true)=List.replicate (n-1) true := by
  rw [predWord_tail]
  cases n <;> simp [List.replicate_succ]

def oldField : Word→Word := nth 0
def newField : Word→Word := nth 1
def actionField : Word→Word := nth 2

def oldIndex (w:Word):Word:=List.replicate ((oldField w).findIdx id) true
def newIndex (w:Word):Word:=List.replicate ((newField w).findIdx id) true
def oldWidth (w:Word):Word:=List.replicate (oldField w).length true
def stepLeft (w:Word):Word:=predWord (oldIndex w)
def stepRight (w:Word):Word:=oldIndex w++[true]

theorem oldIndex_rep : WRep oldIndex :=
  PCMWordCompFull.wordComp (fun w=>List.replicate (w.findIdx id) true) (nth 0) hotIndex_rep (nth_rep 0)
theorem newIndex_rep : WRep newIndex :=
  PCMWordCompFull.wordComp (fun w=>List.replicate (w.findIdx id) true) (nth 1) hotIndex_rep (nth_rep 1)
theorem oldWidth_rep : WRep oldWidth :=
  PCMWordCompFull.wordComp (fun w=>List.replicate w.length true) (nth 0) ProducerBasic.unary_rep (nth_rep 0)
theorem stepLeft_rep : WRep stepLeft :=
  PCMWordCompFull.wordComp predWord oldIndex predWord_rep oldIndex_rep
theorem stepRight_rep : WRep stepRight :=
  ProducerClockFields.append_rep _ _ oldIndex_rep (ProducerBasic.const_rep [true])

def isAction (a:Word) (w:Word):Bool:=eqConst a (actionField w)
theorem isAction_rep (a:Word) : BRep (isAction a) :=
  PCMBooleanComp.boolComp (eqConst a) (nth 2) (eqConst_rep a) (nth_rep 2)

def atRightWall (w:Word):Bool:=eqW stepRight oldWidth w
theorem atRightWall_rep : BRep atRightWall := eqW_rep _ _ stepRight_rep oldWidth_rep

def rightOK (clip:Bool) (w:Word):Bool:=
  if clip then
    (atRightWall w && eqW oldIndex newIndex w) ||
      (!atRightWall w && eqW stepRight newIndex w)
  else eqW stepRight newIndex w

theorem rightOK_rep (clip:Bool):BRep (rightOK clip) := by
  cases clip
  · exact eqW_rep _ _ stepRight_rep newIndex_rep
  · exact PCMBooleanClosure.disjunction _ _
      (PCMConjunctionFull.conjunction _ _ atRightWall_rep (eqW_rep _ _ oldIndex_rep newIndex_rep))
      (PCMConjunctionFull.conjunction _ _ (PCMBooleanClosure.complement _ atRightWall_rep)
        (eqW_rep _ _ stepRight_rep newIndex_rep))

def moveChecks (clip:Bool) (w:Word):Bool:=
  (isAction [false,false] w && eqW stepLeft newIndex w) ||
  (isAction [false,true] w && eqW oldIndex newIndex w) ||
  (isAction [true,false] w && rightOK clip w)

theorem moveChecks_rep (clip:Bool):BRep (moveChecks clip) :=
  PCMBooleanClosure.disjunction _ _
    (PCMBooleanClosure.disjunction _ _
      (PCMConjunctionFull.conjunction _ _ (isAction_rep _) (eqW_rep _ _ stepLeft_rep newIndex_rep))
      (PCMConjunctionFull.conjunction _ _ (isAction_rep _) (eqW_rep _ _ oldIndex_rep newIndex_rep)))
    (PCMConjunctionFull.conjunction _ _ (isAction_rep _) (rightOK_rep clip))

def hotCheckPair (w:Word):Bool:=
  hotShape (oldField w) && hotShape (newField w) &&
    lengthEq (pairRaw (oldField w) (newField w))

theorem hotCheckPair_rep : BRep hotCheckPair :=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMBooleanComp.boolComp _ _ hotShape_rep (nth_rep 0))
      (PCMBooleanComp.boolComp _ _ hotShape_rep (nth_rep 1)))
    (PCMBooleanComp.boolComp _ _ lengthEq_rep
      (PCMPairFull.pair _ _ (nth_rep 0) (nth_rep 1)))

def headStepCheck (clip:Bool) (w:Word):Bool:=
  arity 3 w && hotCheckPair w && moveChecks clip w

theorem headStepCheck_rep (clip:Bool):BRep (headStepCheck clip) :=
  PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _ (arity_rep 3) hotCheckPair_rep)
    (moveChecks_rep clip)

theorem headFields (old new act:Word) :
    oldField (encode [old,new,act])=old ∧ newField (encode [old,new,act])=new ∧
    actionField (encode [old,new,act])=act := by
  exact ⟨nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)⟩

theorem hotPair_exact (old new act:Word) :
    hotCheckPair (encode [old,new,act])=true ↔
      ∃ h j,decodeHot old.length old=some h ∧ decodeHot old.length new=some j := by
  obtain ⟨ho,hn,ha⟩:=headFields old new act
  unfold hotCheckPair lengthEq
  rw [ho,hn,left_pair,right_pair,Bool.and_eq_true,Bool.and_eq_true,hotShape_exact,hotShape_exact]
  constructor
  · rintro ⟨⟨hO,hN⟩,he⟩
    have hlen:old.length=new.length:=beq_iff_eq.mp he
    obtain ⟨h,hh⟩:=Option.isSome_iff_exists.mp hO
    obtain ⟨j,hj⟩:=Option.isSome_iff_exists.mp hN
    exact ⟨h,j,hh,by rw [hlen];exact hj⟩
  · rintro ⟨h,j,hh,hj⟩
    obtain ⟨hj',he⟩:=decodeHot_exact.mp hj
    have hl:new.length=old.length:=by rw [he,oneHot_length]
    refine ⟨⟨by simp [hh],?_⟩,by simp [hl]⟩
    rw [hl,hj]
    rfl

theorem decodeTrit_cases {act:Word} {a:Nat} (h:decodeTrit act=some a) :
    (a=0 ∧ act=[false,false]) ∨ (a=1 ∧ act=[false,true]) ∨ (a=2 ∧ act=[true,false]) := by
  cases act with
  | nil=>simp [decodeTrit] at h
  | cons b act=>
    cases act with
    | nil=>simp [decodeTrit] at h
    | cons c rest=>
      cases rest with
      | nil=>cases b <;> cases c <;> simp [decodeTrit,beValue,bitNat] at h ⊢ <;> omega
      | cons d rest=>simp [decodeTrit] at h

theorem moveChecks_exact (clip:Bool) (old new act:Word) {h j a:Nat}
    (ho:decodeHot old.length old=some h) (hn:decodeHot old.length new=some j)
    (ha:decodeTrit act=some a) :
    moveChecks clip (encode [old,new,act])=true ↔
      j=(if clip then min (old.length-1) (moveHead h a) else moveHead h a) := by
  obtain ⟨hbound,he⟩:=decodeHot_exact.mp ho
  obtain ⟨jbound,je⟩:=decodeHot_exact.mp hn
  have hh:old.findIdx id=h:=by rw [he,oneHot_findIdx hbound]
  have hj:new.findIdx id=j:=by rw [je,oneHot_findIdx jbound]
  obtain ⟨hol,hnl,hal⟩:=headFields old new act
  let w:=encode [old,new,act]
  have hi:oldIndex w=List.replicate h true:=by simp [oldIndex,w,hol,hh]
  have ji:newIndex w=List.replicate j true:=by simp [newIndex,w,hnl,hj]
  have wi:oldWidth w=List.replicate old.length true:=by simp [oldWidth,w,hol]
  have sl:stepLeft w=List.replicate (h-1) true:=by rw [stepLeft,hi,predWord_unary]
  have sr:stepRight w=List.replicate (h+1) true:=by
    rw [stepRight,hi]
    exact (PCMTablesTail.rep_tail h).symm
  have heq : ∀ m n:Nat,(List.replicate m true==List.replicate n true)=true ↔ m=n := by
    intro m n
    simp [beq_iff_eq,List.replicate_inj]
  change moveChecks clip w=true ↔ _
  unfold moveChecks rightOK atRightWall isAction eqConst eqW eqPair
  simp only [left_pair,right_pair,hi,ji,wi,sl,sr,w,hal]
  rcases decodeTrit_cases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;>
    cases clip <;> simp [moveHead,beq_iff_eq,List.replicate_inj] <;> omega

theorem headStepCheck_exact_valid (clip:Bool) (old new act:Word) {h j a:Nat}
    (ho:decodeHot old.length old=some h) (hn:decodeHot old.length new=some j)
    (ha:decodeTrit act=some a) :
    headStepCheck clip (encode [old,new,act])=true ↔
      j=(if clip then min (old.length-1) (moveHead h a) else moveHead h a) := by
  unfold headStepCheck
  rw [Bool.and_eq_true,Bool.and_eq_true,arity_encode_exact,hotPair_exact,moveChecks_exact clip old new act ho hn ha]
  simp [ho,hn]

/-- Exact local native check without trusting decoded values; it rejects
wrong width, malformed one-hot heads, malformed actions, and any wrong
successor head. Clip is true for the finite input tape and false for work. -/
theorem headStepCheck_exact (clip:Bool) (old new act:Word) :
    headStepCheck clip (encode [old,new,act])=true ↔
      ∃ h j a,decodeHot old.length old=some h ∧ decodeHot old.length new=some j ∧
      decodeTrit act=some a ∧ j=(if clip then min (old.length-1) (moveHead h a) else moveHead h a) := by
  constructor
  · intro H
    have hpair: (arity 3 (encode [old,new,act]) && hotCheckPair (encode [old,new,act]))=true:=
      (Bool.and_eq_true_iff.mp H).1
    have hh:hotCheckPair (encode [old,new,act])=true:=(Bool.and_eq_true_iff.mp hpair).2
    have hm:moveChecks clip (encode [old,new,act])=true:=(Bool.and_eq_true_iff.mp H).2
    obtain ⟨h,j,ho,hn⟩:=(hotPair_exact old new act).mp hh
    have ha:(decodeTrit act).isSome:=by
      have hf:actionField (encode [old,new,act])=act:=(headFields old new act).2.2
      unfold moveChecks isAction eqConst at hm
      rw [hf] at hm
      rcases Bool.or_eq_true_iff.mp hm with h|h
      · rcases Bool.or_eq_true_iff.mp h with h|h
        · have he:=beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
          rw [he];decide
        · have he:=beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
          rw [he];decide
      · have he:=beq_iff_eq.mp (Bool.and_eq_true_iff.mp h).1
        rw [he];decide
    obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp ha
    exact ⟨h,j,a,ho,hn,ha,(headStepCheck_exact_valid clip old new act ho hn ha).mp H⟩
  · rintro ⟨h,j,a,ho,hn,ha,he⟩
    exact (headStepCheck_exact_valid clip old new act ho hn ha).mpr he

end ATG.PaperII.PCMRecordHeadStep

#print axioms ATG.PaperII.PCMRecordHeadStep.eqW_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.eqW_exact
#print axioms ATG.PaperII.PCMRecordHeadStep.predWord_tail
#print axioms ATG.PaperII.PCMRecordHeadStep.predWord_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.predWord_unary
#print axioms ATG.PaperII.PCMRecordHeadStep.oldIndex_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.newIndex_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.oldWidth_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.stepLeft_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.stepRight_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.isAction_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.atRightWall_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.rightOK_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.moveChecks_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.hotCheckPair_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.headStepCheck_rep
#print axioms ATG.PaperII.PCMRecordHeadStep.headFields
#print axioms ATG.PaperII.PCMRecordHeadStep.hotPair_exact
#print axioms ATG.PaperII.PCMRecordHeadStep.decodeTrit_cases
#print axioms ATG.PaperII.PCMRecordHeadStep.moveChecks_exact
#print axioms ATG.PaperII.PCMRecordHeadStep.headStepCheck_exact_valid
#print axioms ATG.PaperII.PCMRecordHeadStep.headStepCheck_exact
