import PaperIIPCMRecordHot
namespace ATG.PaperII.PCMRecordLocal
open PaperI.Native PCMKernelClosure

def lengthEq (w : Word) : Bool := (left w).length==(right w).length

theorem lengthEq_rep : BRep lengthEq := by
  have hl:=PCMWordCompFull.wordComp _ left ProducerBasic.unary_rep PCMLeft.left_rep
  have hr:=PCMWordCompFull.wordComp _ right ProducerBasic.unary_rep PCMRight.right_rep
  have hP:=PCMPairFull.pair _ _ hl hr
  have h:=PCMBooleanComp.boolComp _ _ PCMEquality.eq_rep hP
  have he:(fun w=>eqPair (pairRaw (List.replicate (left w).length true) (List.replicate (right w).length true)))=lengthEq:=by
    funext w
    simp [eqPair,left_pair,right_pair,lengthEq]
  rwa [he] at h

def hotField (w : Word) : Bool := lengthEq w&&PCMRecordHot.hotShape (right w)

theorem hotField_rep : BRep hotField :=
  PCMConjunctionFull.conjunction _ _ lengthEq_rep
    (PCMBooleanComp.boolComp _ right PCMRecordHot.hotShape_rep PCMRight.right_rep)

/-- Original supplied decoder checks BOTH specified width and exact
one-hot field. The expected width is represented by actual first-field
length, never an external claimed number. -/
theorem hotField_exact (u w : Word) :
    hotField (pairRaw u w)=(decodeHot u.length w).isSome := by
  unfold hotField lengthEq
  rw [left_pair,right_pair]
  by_cases h:u.length=w.length
  · simp [h,PCMRecordHot.hotShape_exact]
    exact Bool.eq_iff_iff.mpr (PCMRecordHot.hotShape_exact w)
  · have hN:(decodeHot u.length w).isSome=false:=by
      cases hd:decodeHot u.length w with
      | none=>rfl
      | some i=>
        obtain ⟨_,he⟩:=decodeHot_exact.mp hd
        have hv:=congrArg List.length he
        simp [oneHot_length] at hv
        exact False.elim (h hv.symm)
    rw [hN]
    simp [beq_eq_false_iff_ne.mpr h]

def eqConst (c : Word) (w : Word) : Bool:=w==c

theorem eqConst_rep (c : Word) : BRep (eqConst c) := by
  have hP:=PCMPairFull.pair id _ PCMIdentity.identity_rep (ProducerBasic.const_rep c)
  simpa [eqConst,eqPair,left_pair,right_pair] using PCMBooleanComp.boolComp _ _ PCMEquality.eq_rep hP

def tritShape (w : Word):Bool:=eqConst [false,false] w||eqConst [false,true] w||eqConst [true,false] w

theorem tritShape_rep : BRep tritShape :=
  PCMBooleanClosure.disjunction _ _ (PCMBooleanClosure.disjunction _ _ (eqConst_rep _) (eqConst_rep _)) (eqConst_rep _)

theorem tritShape_exact (w : Word) : tritShape w=(decodeTrit w).isSome := by
  cases w with
  | nil=>rfl
  | cons b w=>
    cases w with
    | nil=>cases b <;> rfl
    | cons c w=>
      cases w with
      | nil=>cases b <;> cases c <;> rfl
      | cons d w=>simp [tritShape,eqConst,decodeTrit]

#print axioms hotField_rep
#print axioms hotField_exact
#print axioms tritShape_rep
#print axioms tritShape_exact
end ATG.PaperII.PCMRecordLocal
