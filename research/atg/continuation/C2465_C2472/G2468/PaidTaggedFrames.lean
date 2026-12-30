import PaidPost
import PostStage2465

namespace ATG.PaperII.BatchDynamic2468
open ATG.PaperII.BatchState2465
open ATG.PaperII.PaidClock2470 (ctxState)
open ATG.PaperII.BatchPhysical2451 (statePayload Pair guardStage)
open ATG.PaperII.BatchPhysical2471 (taggedEntry taggedAnswer taggedContinue)
open PCMKernelClosure PCMRecordCompose PCMRecordFields PCMRecordLocal PCMEnum
open PaperI.Native ConePack
open BatchRuntime2443 (sourceSeed)
set_option maxHeartbeats 400000

def dummyStart : Word := ctxState 1 0 0 []
def dummyDone : Word := ctxState 1 1 0 []

def prepTagged (w : Word) : Word :=
  if liveEntry w then prepFirst (entryFrame w) else dummyStart

theorem prepTagged_rep : WRep prepTagged :=
  PCMConditionalWord.ifWord_rep liveEntry (fun w=>prepFirst (entryFrame w)) (fun _=>dummyStart)
    liveEntry_rep (PCMWordCompFull.wordComp prepFirst entryFrame prepFirst_rep entryFrame_rep)
    (ProducerBasic.const_rep dummyStart)

theorem prepTagged_live (m : Nat) (F : Word) (ij : Pair) (ps : List Pair)
    (h : (RawParser.parse (mark F)).isSome=true) :
    prepTagged (taggedEntry m F (ij::ps)) =
      ctxState (m+2) 0 (routineAt ij.1).degree (statePayload m F (ij::ps)) := by
  unfold prepTagged
  rw [liveEntry_exact,entryFrame_exact]
  simp only [h,List.isEmpty_cons,Bool.not_false,Bool.true_and,ite_true]
  exact prepFirst_exact _ _ _ _

theorem prepTagged_bad (m : Nat) (F : Word) (ps : List Pair)
    (h : (RawParser.parse (mark F)).isSome=false) :
    prepTagged (taggedEntry m F ps)=dummyStart := by
  simp [prepTagged,liveEntry_exact,h]

def dummyFlag (w : Word) : Bool := nth 3 w == []
theorem dummyFlag_rep : BRep dummyFlag :=
  PCMBooleanComp.boolComp (eqConst []) (nth 3) (eqConst_rep []) (nth_rep 3)

theorem dummyFlag_done : dummyFlag dummyDone=true := by
  unfold dummyFlag dummyDone ctxState
  rw [nth_encode _ _ (by simp)]
  rfl

theorem nonempty_statePayload (m : Nat) (F : Word) (ps : List Pair) :
    statePayload m F ps ≠ [] := by
  unfold statePayload
  simp [encode,RawParser.pairEncode]

def midTagged (f : Word→Word) (w : Word) : Word :=
  if dummyFlag w then dummyStart else prepSecond f w

theorem midTagged_rep (f : Word→Word) (hf : WRep f) : WRep (midTagged f) :=
  PCMConditionalWord.ifWord_rep dummyFlag (fun _=>dummyStart) (prepSecond f)
    dummyFlag_rep (ProducerBasic.const_rep dummyStart) (prepSecond_rep f hf)

theorem midTagged_live (f : Word→Word) (hf : PaidRunner f) (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) :
    midTagged f (ctxState (m+2) ((m+2)^(routineAt ij.1).degree) (routineAt ij.1).degree (statePayload m F (ij::ps))) =
      ctxState (m+2) 0 (routineAt ij.2).degree
        (encode [statePayload m F (ij::ps),PCMClocked.searchValue (routineAt ij.1) (sourceSeed m)]) := by
  unfold midTagged dummyFlag
  have h3 : nth 3 (ctxState (m+2) ((m+2)^(routineAt ij.1).degree) (routineAt ij.1).degree (statePayload m F (ij::ps))) =
    statePayload m F (ij::ps) := nth_encode _ _ (by simp)
  rw [h3]
  change (if (statePayload m F (ij::ps) == []) then dummyStart else _) = _
  simp only [beq_iff_eq,nonempty_statePayload,if_false]
  exact prepSecond_exact f hf m F ij ps

theorem midTagged_dummy (f : Word→Word) : midTagged f dummyDone=dummyStart := by
  simp [midTagged,dummyFlag_done]

def endTagged (g : Word→Word) (w : Word) : Word :=
  if dummyFlag w then [false,false] else g w

theorem endTagged_rep (g : Word→Word) (hg : WRep g) : WRep (endTagged g) :=
  PCMConditionalWord.ifWord_rep dummyFlag (fun _=>[false,false]) g
    dummyFlag_rep (ProducerBasic.const_rep [false,false]) hg

theorem endTagged_live (r : Routine) (g : Word→Word)
    (hg : ∀ m F ij ps,g (secondDone m F ij ps)=match guardStage r m F ij with
      | none=>true::statePayload m F ps
      | some row=>[false,row.bit])
    (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) :
    endTagged g (secondDone m F ij ps) =
      match guardStage r m F ij with
      | none=>taggedContinue m F ps
      | some row=>taggedAnswer row.bit := by
  unfold endTagged
  have he : dummyFlag (secondDone m F ij ps)=false := by
    unfold dummyFlag secondDone ctxState
    rw [nth_encode _ _ (by simp)]
    apply Bool.eq_false_of_not_eq_true
    intro h
    have he := beq_iff_eq.mp h
    change encode [statePayload m F (ij::ps),PCMClocked.searchValue (routineAt ij.1) (sourceSeed m)]=[] at he
    simp [encode,RawParser.pairEncode] at he
  simp only [he,Bool.false_eq_true,if_false]
  exact hg _ _ _ _

theorem endTagged_dummy (g : Word→Word) : endTagged g dummyDone=[false,false] := by
  simp [endTagged,dummyFlag_done]

#print axioms prepTagged_rep
#print axioms prepTagged_live
#print axioms prepTagged_bad
#print axioms midTagged_rep
#print axioms midTagged_live
#print axioms midTagged_dummy
#print axioms endTagged_rep
#print axioms endTagged_live
#print axioms endTagged_dummy
end ATG.PaperII.BatchDynamic2468
