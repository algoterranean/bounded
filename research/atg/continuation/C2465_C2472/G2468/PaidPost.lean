import PaidFrames

namespace ATG.PaperII.BatchDynamic2468
open ATG.PaperII.BatchState2465
open ATG.PaperII.PaidClock2470 (ctxState)
open PCMEnum PCMKernelClosure PCMRecordCompose PCMRecordFields
open PNP.TM
open PaperI.Native ConePack
open BatchRuntime2443 (sourceSeed)
open ATG.PaperII.BatchPhysical2451 (statePayload Pair)
open CanonicalClockNative (U)
set_option maxHeartbeats 400000

def savedState (w : Word) : Word := nth 0 (nth 3 w)
theorem savedState_rep : WRep savedState :=
  PCMWordCompFull.wordComp (nth 0) (nth 3) (nth_rep 0) (nth_rep 3)

def savedG (w : Word) : Word := nth 1 (nth 3 w)
theorem savedG_rep : WRep savedG :=
  PCMWordCompFull.wordComp (nth 1) (nth 3) (nth_rep 1) (nth_rep 3)

def result1 (f : Word→Word) (w : Word) : Word := f (callArg 1 savedState (nth 1) w)
theorem result1_rep (f : Word→Word) (hf : WRep f) : WRep (result1 f) :=
  PCMWordCompFull.wordComp f (callArg 1 savedState (nth 1)) hf (callArg_rep _ _ _ savedState_rep (nth_rep 1))

def secondDone (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) : Word :=
  ctxState (m+2) ((m+2)^(routineAt ij.2).degree) (routineAt ij.2).degree
    (encode [statePayload m F (ij::ps),PCMClocked.searchValue (routineAt ij.1) (sourceSeed m)])

theorem secondDone_fields (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) :
    savedState (secondDone m F ij ps)=statePayload m F (ij::ps) ∧
    savedG (secondDone m F ij ps)=PCMClocked.searchValue (routineAt ij.1) (sourceSeed m) ∧
    nth 1 (secondDone m F ij ps)=U ((m+2)^(routineAt ij.2).degree) := by
  let x := encode [statePayload m F (ij::ps),PCMClocked.searchValue (routineAt ij.1) (sourceSeed m)]
  let w := secondDone m F ij ps
  have h3 : nth 3 w=x := nth_encode _ _ (by simp)
  have h1 : nth 1 w=U ((m+2)^(routineAt ij.2).degree) := nth_encode _ _ (by simp)
  change nth 0 (nth 3 w)=_ ∧ nth 1 (nth 3 w)=_ ∧ nth 1 w=_
  rw [h3,h1]
  unfold x
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  exact ⟨rfl,rfl,rfl⟩

theorem result1_exact (f : Word→Word) (hf : PaidRunner f) (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) :
    result1 f (secondDone m F ij ps)=PCMClocked.searchValue (routineAt ij.2) (sourceSeed m) := by
  obtain ⟨hs,hG,hcap⟩:=secondDone_fields m F ij ps
  unfold result1 callArg packFields
  simp only [List.map_cons,List.map_nil,hs,hcap,(descriptor_fields_exact _ _ _ _).2,(frame_fields_exact _ _ _ _).1]
  simp only [strip,sourceSeed,unmark_mark,Option.getD_some]
  exact hf _ _

def finalArg (f : Word→Word) : Word→Word :=
  packFields [fun w=>nth 0 (savedState w),fun w=>mark (nth 1 (savedState w)),
    savedG,result1 f,fun w=>nextFrame (savedState w)]

theorem finalArg_rep (f : Word→Word) (hf : WRep f) : WRep (finalArg f) := by
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with h|h|h|h|h
  · rw [h];exact PCMWordCompFull.wordComp (nth 0) savedState (nth_rep 0) savedState_rep
  · rw [h];exact PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep
      (PCMWordCompFull.wordComp (nth 1) savedState (nth_rep 1) savedState_rep)
  · rw [h];exact savedG_rep
  · rw [h];exact result1_rep _ hf
  · rw [h];exact PCMWordCompFull.wordComp nextFrame savedState nextFrame_rep savedState_rep

theorem finalArg_exact (f : Word→Word) (hf : PaidRunner f) (m : Nat) (F : Word) (ij : Pair) (ps : List Pair) :
    finalArg f (secondDone m F ij ps)=resultInput m (mark F)
      (PCMClocked.searchValue (routineAt ij.1) (sourceSeed m))
      (PCMClocked.searchValue (routineAt ij.2) (sourceSeed m))
      (statePayload m F ps) := by
  obtain ⟨hs,hG,_⟩:=secondDone_fields m F ij ps
  obtain ⟨h0,h1,_,_⟩:=frame_fields_exact m F ij ps
  unfold finalArg packFields resultInput
  simp only [List.map_cons,List.map_nil,hs,hG,h0,h1,result1_exact _ hf,nextFrame_exact]

theorem actual_paid_post (r : Routine) (f : Word→Word) (hf : WRep f) (he : PaidRunner f) :
    ∃ g : Word→Word,WRep g ∧ ∀ m F ij ps,
      g (secondDone m F ij ps) =
        match ATG.PaperII.BatchPhysical2451.guardStage r m F ij with
        | none=>true::statePayload m F ps
        | some row=>[false,row.bit] := by
  obtain ⟨g,hg,hex⟩:=actual_tagOutput r
  refine ⟨fun w=>g (finalArg f w),PCMWordCompFull.wordComp g (finalArg f) hg (finalArg_rep f hf),?_⟩
  intro m F ij ps
  change g (finalArg f (secondDone m F ij ps))=_
  rw [finalArg_exact _ he,hex,stageData_guardStage]
  rfl

#print axioms secondDone_fields
#print axioms result1_rep
#print axioms result1_exact
#print axioms finalArg_rep
#print axioms finalArg_exact
#print axioms actual_paid_post
end ATG.PaperII.BatchDynamic2468
