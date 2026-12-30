import DynamicStage

namespace ATG.PaperII.BatchDynamic2468
open ATG.PaperII.BatchRegion2460
open BatchModel BatchRuntime2443
open PCMEnum PCMKernelClosure PCMRecordCompose PCMRecordFields PCMRecordLocal
open PaperI.Native ConePack
set_option maxHeartbeats 150000

/-- Stage input includes the exact precomputed next workspace payload.
No descriptor execution or next schedule needs to be repeated to render
the stage output. -/
def resultInput (m : Nat) (F G H N : Word) : Word := encode [sourceSeed m,F,G,H,N]
def resultArg : Word→Word := packFields [nth 0,nth 1,nth 2,nth 3]
theorem resultArg_rep : WRep resultArg := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h <;> rw [h] <;> exact nth_rep _

theorem resultArg_exact (m : Nat) (F G H N : Word) :
    resultArg (resultInput m F G H N)=input m F G H := by
  have h0 : nth 0 (resultInput m F G H N)=sourceSeed m:=nth_encode _ _ (by simp)
  have h1 : nth 1 (resultInput m F G H N)=F:=nth_encode _ _ (by simp)
  have h2 : nth 2 (resultInput m F G H N)=G:=nth_encode _ _ (by simp)
  have h3 : nth 3 (resultInput m F G H N)=H:=nth_encode _ _ (by simp)
  unfold resultArg packFields input
  simp only [List.map_cons,List.map_nil,h0,h1,h2,h3]

def selectedWord (s : Word→Word) (w : Word) : Word := s (resultArg w)
theorem selectedWord_rep (s : Word→Word) (hs : WRep s) : WRep (selectedWord s) :=
  PCMWordCompFull.wordComp s resultArg hs resultArg_rep

def hit (s : Word→Word) (w : Word) : Bool := !(selectedWord s w == [])
theorem hit_rep (s : Word→Word) (hs : WRep s) : BRep (hit s) :=
  PCMBooleanClosure.complement (fun w=>selectedWord s w == [])
    (PCMBooleanComp.boolComp (eqConst []) (selectedWord s) (eqConst_rep []) (selectedWord_rep s hs))

def answer (s : Word→Word) (w : Word) : Word := false :: nth 1 (selectedWord s w)
theorem answer_rep (s : Word→Word) (hs : WRep s) : WRep (answer s) :=
  ProducerClockFields.append_rep (fun _=>[false]) (fun w=>nth 1 (selectedWord s w))
    (ProducerBasic.const_rep _)
    (PCMWordCompFull.wordComp (nth 1) (selectedWord s) (nth_rep 1) (selectedWord_rep s hs))

def continuation (w : Word) : Word := [true] ++ nth 4 w
theorem continuation_rep : WRep continuation := by
  exact ProducerClockFields.append_rep (fun _=>[true]) (nth 4) (ProducerBasic.const_rep [true]) (nth_rep 4)

def tagOutput (s : Word→Word) (w : Word) : Word :=
  if hit s w then answer s w else continuation w

theorem tagOutput_rep (s : Word→Word) (hs : WRep s) : WRep (tagOutput s) :=
  PCMConditionalWord.ifWord_rep (hit s) (answer s) continuation (hit_rep s hs) (answer_rep s hs) continuation_rep

#print axioms resultArg_rep
#print axioms resultArg_exact
#print axioms hit_rep
#print axioms answer_rep
#print axioms continuation_rep
#print axioms tagOutput_rep
end ATG.PaperII.BatchDynamic2468
