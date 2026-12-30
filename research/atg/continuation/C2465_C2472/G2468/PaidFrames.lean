import TaggedResult
import StateFrames2465
import PaidClockContext2470
import PaperIIPCMTraceDimArithmetic

namespace ATG.PaperII.BatchDynamic2468
open ATG.PaperII.BatchState2465
open ATG.PaperII.PaidClock2470 (ctxState)
open PCMEnum PCMKernelClosure PCMRecordCompose PCMRecordFields
open PNP.TM
open PaperI.Native ConePack
open BatchRuntime2443 (sourceSeed generatorClock)
open ATG.PaperII.BatchPhysical2451 (statePayload Pair)
open CanonicalClockNative (U)
set_option maxHeartbeats 400000

def baseField (w : Word) : Word := nth 0 w ++ [true]
theorem baseField_rep : WRep baseField :=
  ProducerClockFields.append_rep (nth 0) (fun _=>[true]) (nth_rep 0) (ProducerBasic.const_rep [true])

def degreeField (k : Nat) (w : Word) : Word :=
  PCMTraceDims.unaryOf (fun w=>nth 1 (descriptorField k w)) w ++ [true]

theorem degreeField_rep (k : Nat) : WRep (degreeField k) :=
  ProducerClockFields.append_rep (PCMTraceDims.unaryOf (fun w=>nth 1 (descriptorField k w)))
    (fun _=>[true])
    (PCMTraceDims.unaryOf_rep _ (PCMWordCompFull.wordComp (nth 1) (descriptorField k)
      (nth_rep 1) (descriptorField_rep k))) (ProducerBasic.const_rep [true])

theorem baseField_exact (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) :
    baseField (statePayload m F (ij::ps)) = U (m+2) := by
  unfold baseField
  rw [(frame_fields_exact _ _ _ _).1]
  simp [sourceSeed,mark,U,List.replicate_add,Nat.add_assoc]

theorem degreeField_exact (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) :
    degreeField 0 (statePayload m F (ij::ps))=U ((routineAt ij.1).degree) ∧
    degreeField 1 (statePayload m F (ij::ps))=U ((routineAt ij.2).degree) := by
  unfold degreeField PCMTraceDims.unaryOf
  dsimp only
  obtain ⟨h0,h1⟩:=descriptor_fields_exact m F ij ps
  rw [h0,h1]
  unfold encodeRoutine
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  simp [U,Routine.degree,List.replicate_add]

def prepFirst : Word→Word := packFields [baseField,fun _=>[],degreeField 0,id]
theorem prepFirst_rep : WRep prepFirst := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h
  · rw [h];exact baseField_rep
  · rw [h];exact ProducerBasic.const_rep []
  · rw [h];exact degreeField_rep _
  · rw [h];exact PCMIdentity.identity_rep

theorem prepFirst_exact (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) :
    prepFirst (statePayload m F (ij::ps)) =
      ctxState (m+2) 0 (routineAt ij.1).degree (statePayload m F (ij::ps)) := by
  unfold prepFirst packFields ctxState
  simp only [List.map_cons,List.map_nil,baseField_exact,(degreeField_exact _ _ _ _).1]
  rfl

/-- Exact paid routine wrapper specification; D implements it with
actual shadow execution and input cap. Not an unpaid WRep assumption. -/
def PaidRunner (f : Word→Word) : Prop :=
  ∀ (r : Routine) (m : Nat),
    f (encode [encodeRoutine r,List.replicate m true,U ((m+2)^r.degree)]) =
      PCMClocked.searchValue r (sourceSeed m)

def callArg (k : Nat) (state cap : Word→Word) : Word→Word :=
  packFields [fun w=>descriptorField k (state w),fun w=>strip (nth 0 (state w)),cap]
theorem callArg_rep (k : Nat) (state cap : Word→Word) (hs : WRep state) (hc : WRep cap) :
    WRep (callArg k state cap) := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h
  · rw [h];exact PCMWordCompFull.wordComp (descriptorField k) state (descriptorField_rep k) hs
  · rw [h];exact PCMWordCompFull.wordComp strip (fun w=>nth 0 (state w)) PCMStrip.strip_rep
      (PCMWordCompFull.wordComp (nth 0) state (nth_rep 0) hs)
  · rw [h];exact hc

theorem callArg_first_exact (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) :
    callArg 0 (nth 3) (nth 1)
      (ctxState (m+2) ((m+2)^(routineAt ij.1).degree) (routineAt ij.1).degree (statePayload m F (ij::ps))) =
      encode [encodeRoutine (routineAt ij.1),List.replicate m true,U ((m+2)^(routineAt ij.1).degree)] := by
  unfold callArg packFields
  have h3 : nth 3 (ctxState (m+2) ((m+2)^(routineAt ij.1).degree) (routineAt ij.1).degree (statePayload m F (ij::ps))) =
      statePayload m F (ij::ps) := nth_encode _ _ (by simp)
  have h1 : nth 1 (ctxState (m+2) ((m+2)^(routineAt ij.1).degree) (routineAt ij.1).degree (statePayload m F (ij::ps))) =
      U ((m+2)^(routineAt ij.1).degree) := nth_encode _ _ (by simp)
  simp only [List.map_cons,List.map_nil,h3,h1,(descriptor_fields_exact _ _ _ _).1,(frame_fields_exact _ _ _ _).1]
  simp [strip,sourceSeed,unmark_mark]

def result0 (f : Word→Word) (w : Word) : Word := f (callArg 0 (nth 3) (nth 1) w)
theorem result0_rep (f : Word→Word) (hf : WRep f) : WRep (result0 f) :=
  PCMWordCompFull.wordComp f (callArg 0 (nth 3) (nth 1)) hf (callArg_rep _ _ _ (nth_rep 3) (nth_rep 1))

def nextContext (f : Word→Word) : Word→Word := packFields [nth 3,result0 f]
theorem nextContext_rep (f : Word→Word) (hf : WRep f) : WRep (nextContext f) := by
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with h|h
  · rw [h];exact nth_rep 3
  · rw [h];exact result0_rep f hf

def prepSecond (f : Word→Word) : Word→Word :=
  packFields [nth 0,fun _=>[],fun w=>degreeField 1 (nth 3 w),nextContext f]

theorem prepSecond_rep (f : Word→Word) (hf : WRep f) : WRep (prepSecond f) := by
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with h|h|h|h
  · rw [h];exact nth_rep 0
  · rw [h];exact ProducerBasic.const_rep []
  · rw [h];exact PCMWordCompFull.wordComp (degreeField 1) (nth 3) (degreeField_rep 1) (nth_rep 3)
  · rw [h];exact nextContext_rep f hf

theorem prepSecond_exact (f : Word→Word) (hf : PaidRunner f) (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) :
    prepSecond f (ctxState (m+2) ((m+2)^(routineAt ij.1).degree) (routineAt ij.1).degree (statePayload m F (ij::ps))) =
    ctxState (m+2) 0 (routineAt ij.2).degree
      (encode [statePayload m F (ij::ps),PCMClocked.searchValue (routineAt ij.1) (sourceSeed m)]) := by
  let x:=statePayload m F (ij::ps)
  let w:=ctxState (m+2) ((m+2)^(routineAt ij.1).degree) (routineAt ij.1).degree x
  have h0 : nth 0 w = U (m+2) := nth_encode _ _ (by simp)
  have h3 : nth 3 w = x := nth_encode _ _ (by simp)
  have hG : result0 f w = PCMClocked.searchValue (routineAt ij.1) (sourceSeed m) := by
    unfold result0 w x
    rw [callArg_first_exact]
    exact hf _ _
  unfold prepSecond packFields nextContext
  change encode [nth 0 w,[],degreeField 1 (nth 3 w),encode [nth 3 w,result0 f w]]=_
  rw [h0,h3,hG]
  unfold x
  rw [(degreeField_exact _ _ _ _).2]
  rfl

#print axioms baseField_rep
#print axioms degreeField_rep
#print axioms baseField_exact
#print axioms degreeField_exact
#print axioms prepFirst_exact
#print axioms callArg_rep
#print axioms callArg_first_exact
#print axioms prepSecond_rep
#print axioms prepSecond_exact
end ATG.PaperII.BatchDynamic2468
