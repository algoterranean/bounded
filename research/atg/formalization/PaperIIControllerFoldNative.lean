import PaperIIControllerStageNative
import PaperIISourceGuardedIteration
set_option maxHeartbeats 600000
set_option maxRecDepth 5000
namespace ATG.PaperII.ControllerFoldNative
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open PCMRecordHeadStep ConePack Loader DynamicStages FiniteList
open CanonicalClockNative (U)
open SourceGuardedIteration
noncomputable section

def stageWord (s:Stage):Word:=encode [markedCode .decision s.generator,markedCode .decision s.positive,markedCode .decision s.negative]
def stagesWord (ss:List Stage):Word:=encode (ss.map stageWord)
def params (ss:List Stage):Word:=encode [stagesWord ss,U ss.length]
def state (b:Bool) (ss:List Stage) (i:Nat):Word:=
  encode [stagesWord ss,U i,markedCode .decision (compiled b (ss.drop i))]

def init (b:Bool):Word→Word:=packFields [nth 0,nth 1,fun _=>markedCode .decision (terminalCode b)]
theorem init_rep (b:Bool):WRep (init b):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  exact nth_rep 0
  exact nth_rep 1
  exact ProducerBasic.const_rep _
def index (w:Word):Word:=predWord (nth 1 w)
theorem index_rep:WRep index:=wordComp predWord (nth 1) predWord_rep (nth_rep 1)
def nextStage (w:Word):Word:=PCMIndexFull.lookup (pairRaw (index w) (nth 0 w))
theorem nextStage_rep:WRep nextStage:=wordComp PCMIndexFull.lookup (fun w=>pairRaw (index w) (nth 0 w))
  PCMIndexFull.lookup_rep (PCMPairFull.pair index (nth 0) index_rep (nth_rep 0))
def nextField (j:Nat) (w:Word):Word:=nth j (nextStage w)
theorem nextField_rep (j:Nat):WRep (nextField j):=wordComp (nth j) nextStage (nth_rep j) nextStage_rep
def stageInput:Word→Word:=packFields [nextField 0,nextField 1,nextField 2,nth 2]
theorem stageInput_rep:WRep stageInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  exact nextField_rep 0
  exact nextField_rep 1
  exact nextField_rep 2
  exact nth_rep 2
def nextCode (w:Word):Word:=ControllerStageNative.emit (stageInput w)
theorem nextCode_rep:WRep nextCode:=wordComp ControllerStageNative.emit stageInput ControllerStageNative.emit_rep stageInput_rep
def body : Word→Word:=packFields [nth 0,index,nextCode]
theorem body_rep:WRep body:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  exact nth_rep 0
  exact index_rep
  exact nextCode_rep

theorem compiled_legal_simple (b:Bool) (ss:List Stage) (h:∀ s∈ss,legalStage s):
    Legal .decision (compiled b ss):=by
  induction ss with
  | nil=>exact terminalCode_legal b
  | cons s ss ih=>
    have hs:=h s (by simp)
    exact dynamicStage_legal _ _ _ _ hs.1 hs.2.1 hs.2.2 (ih (fun e he=>h e (by simp [he])))

theorem init_exact (b:Bool) (ss:List Stage):init b (params ss)=state b ss ss.length:=by
  unfold init packFields state params
  simp only [List.map_cons,List.map_nil]
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  simp [compiled]

theorem body_exact (b:Bool) (ss:List Stage) (i:Nat) (hi:i<ss.length)
    (hl:∀ s∈ss,legalStage s):
    body (state b ss (i+1))=state b ss i:=by
  let w:=state b ss (i+1)
  let s:=ss[i]
  let D:=compiled b (ss.drop (i+1))
  have h0:nth 0 w=stagesWord ss:=nth_encode _ _ (by simp)
  have h1:nth 1 w=U (i+1):=nth_encode _ _ (by simp)
  have h2:nth 2 w=markedCode .decision D:=nth_encode _ _ (by simp)
  have hI:index w=U i:=by rw [index,h1];simp [U,predWord_unary]
  have hS:nextStage w=stageWord s:=by
    rw [nextStage,hI,h0,stagesWord,PCMIndexFull.lookup_encoded]
    simp [U,List.getElem?_map,List.getElem?_eq_getElem hi,s]
  have hIn:stageInput w=ControllerStageNative.stageInput s.generator s.positive s.negative D:=by
    unfold stageInput packFields nextField
    simp only [List.map_cons,List.map_nil,hS,h2]
    unfold stageWord
    rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
    rfl
  have hs:legalStage s:=hl _ (List.getElem_mem hi)
  have hd:Legal .decision D:=compiled_legal_simple b _ (fun e he=>hl e (List.mem_of_mem_drop he))
  have hC:nextCode w=markedCode .decision (dynamicStage s.generator s.positive s.negative D):=by
    rw [nextCode,hIn,ControllerStageNative.emit_exact _ _ _ _ hs.1 hs.2.1 hs.2.2 hd]
  have hDrop:ss.drop i=s::ss.drop (i+1):=List.drop_eq_getElem_cons hi
  change body w=state b ss i
  unfold body packFields state
  simp only [List.map_cons,List.map_nil,h0,hI,hC]
  rw [hDrop]
  rfl

theorem recurrence_exact (b:Bool) (ss:List Stage) (n:Nat) (hn:n≤ss.length)
    (hl:∀ s∈ss,legalStage s):
    recurrence (init b) body (params ss) n=state b ss (ss.length-n):=by
  induction n with
  | zero=>exact init_exact b ss
  | succ n ih=>
    rw [recurrence,ih (by omega)]
    have hi:ss.length-(n+1)<ss.length:=by omega
    have hEq:ss.length-n=ss.length-(n+1)+1:=by omega
    rw [hEq]
    exact body_exact _ _ _ hi hl

/-- Real native bounded fold-right of supplied legal stage descriptor
list. The sole additional condition is an ordinary cap on the exact
suffix states; truncation in generic iterator never changes a legal
state within this cap. -/
theorem fold_rep (b:Bool) (d:Nat):
    ∃ f:Word→Word,WRep f ∧ ∀ ss:List Stage,
      (∀ s∈ss,legalStage s) →
      (∀ i≤ss.length,(state b ss i).length≤((params ss).length+2)^d) →
      f (pairRaw (U ss.length) (params ss))=markedCode .decision (compiled b ss):=by
  obtain ⟨F,hF,eF⟩:=guarded_iteration_exact d (init b) body (init_rep b) body_rep
  refine ⟨fun w=>nth 2 (F w),wordComp (nth 2) F (nth_rep 2) hF,?_⟩
  intro ss hl hcap
  change nth 2 (F (pairRaw (List.replicate ss.length true) (params ss)))=markedCode .decision (compiled b ss)
  rw [eF ss.length (params ss) (fun i hi=>by
    rw [recurrence_exact b ss i hi hl]
    exact hcap _ (by omega)),recurrence_exact b ss _ (by omega) hl]
  simp only [Nat.sub_self,state]
  rw [nth_encode _ _ (by simp)]
  simp

#print axioms init_rep
#print axioms body_rep
#print axioms compiled_legal_simple
#print axioms init_exact
#print axioms body_exact
#print axioms recurrence_exact
#print axioms fold_rep
end
end ATG.PaperII.ControllerFoldNative
