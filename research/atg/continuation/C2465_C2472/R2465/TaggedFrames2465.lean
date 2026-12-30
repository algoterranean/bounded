import StateFrames2465
import TagShim2471
namespace ATG.PaperII.BatchState2465
open BatchPhysical2451 (schedule pairWord statePayload)
open BatchPhysical2471 (taggedEntry taggedContinue taggedAnswer)
open BatchPhysical2459 (Suffix)
open BatchPrefixRuntime (full)
open BatchModel (Raw)
open PCMKernelClosure
open PCMRecordHeadStep (predWord predWord_rep predWord_tail)
open PCMRecordSlices (takeBy takeBy_rep takeBy_exact)
open PCMRecordLocal (eqConst eqConst_rep)
noncomputable section
set_option maxHeartbeats 1000000

def tag (w:Raw):Bool:=eqConst [true] (takeBy (fun _=>[true]) id w)
theorem tag_rep:BRep tag:=
  PCMBooleanComp.boolComp (eqConst [true]) _ (eqConst_rep _) (takeBy_rep _ _ (ProducerBasic.const_rep _) PCMIdentity.identity_rep)

theorem tag_exact (b:Bool)(w:Raw):tag (b::w)=b:=by
  unfold tag
  rw [takeBy_exact]
  · cases b <;> rfl
  · simp

def entryFrame (w:Raw):Raw:=if tag w then predWord w else initialFrame (predWord w)
theorem entryFrame_rep:WRep entryFrame:=
  PCMConditionalWord.ifWord_rep _ _ _ tag_rep predWord_rep
    (PCMWordCompFull.wordComp initialFrame predWord initialFrame_rep predWord_rep)

theorem entryFrame_exact (m:Nat)(F:Raw)(ps:List (Nat×Nat)):
    entryFrame (taggedEntry m F ps)=statePayload m F ps:=by
  by_cases h:ps=schedule m
  · rw [taggedEntry,if_pos h,entryFrame,tag_exact,predWord_tail]
    simp [h,initialFrame_exact]
  · rw [taggedEntry,if_neg h,entryFrame,tag_exact,predWord_tail]
    rfl

def taggedNextFrame (w:Raw):Raw:=true::nextFrame w
theorem taggedNextFrame_rep:WRep taggedNextFrame:=
  ProducerClockFields.append_rep (fun _=>[true]) nextFrame (ProducerBasic.const_rep _) nextFrame_rep

theorem taggedNextFrame_exact (m:Nat)(F:Raw)(ij:Nat×Nat)(ps:List (Nat×Nat)):
    taggedNextFrame (entryFrame (taggedEntry m F (ij::ps)))=taggedContinue m F ps:=by
  rw [entryFrame_exact,taggedNextFrame,nextFrame_exact,taggedContinue]

def exhausted (w:Raw):Bool:=eqConst [true] (PCMRecordFields.nth 2 w)
theorem exhausted_rep:BRep exhausted:=
  PCMBooleanComp.boolComp (eqConst [true]) _ (eqConst_rep _) (PCMRecordFields.nth_rep _)

theorem exhausted_exact (m:Nat)(F:Raw)(ps:List (Nat×Nat)):
    exhausted (statePayload m F ps)=ps.isEmpty:=by
  unfold exhausted statePayload
  rw [PCMRecordFields.nth_encode]
  · cases ps with
    | nil=>rfl
    | cons p ps=>
      have hne:ConePack.encode (pairWord p::ps.map pairWord)≠[true]:=by
        intro h
        have hc:=congrArg ConePack.decode h
        rw [ConePack.decode_complete] at hc
        change some (pairWord p::ps.map pairWord)=some [] at hc
        simp at hc
      simp only [List.map_cons,eqConst,List.isEmpty_cons]
      exact beq_eq_false_iff_ne.mpr hne
  · simp

def taggedExhausted (w:Raw):Bool:=exhausted (entryFrame w)
theorem taggedExhausted_rep:BRep taggedExhausted:=
  PCMBooleanComp.boolComp exhausted entryFrame exhausted_rep entryFrame_rep
theorem taggedExhausted_exact (m:Nat)(F:Raw)(ps:List (Nat×Nat)):
    taggedExhausted (taggedEntry m F ps)=ps.isEmpty:=by
  rw [taggedExhausted,entryFrame_exact,exhausted_exact]

#print axioms taggedExhausted_rep
#print axioms taggedExhausted_exact
#print axioms entryFrame_rep
#print axioms entryFrame_exact
#print axioms taggedNextFrame_rep
#print axioms taggedNextFrame_exact
end
end ATG.PaperII.BatchState2465
