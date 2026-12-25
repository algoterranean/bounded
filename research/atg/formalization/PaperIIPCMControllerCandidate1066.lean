import PaperIIPCMSquareOrdinal1065
import PaperIIControllerFoldCap
import PaperIIPCMLiteralLanes1066
/-! Actual native square-prefix candidate assembly. The supplied
per-stage compiler needs only eventual success at each fixed index;
the represented table builder, completed-prefix checker and legal
right-fold construct the exact common controller Candidate. -/
set_option maxHeartbeats 750000
namespace ATG.PaperII.PCMControllerCandidate1066
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordLocal
open PCMWordCompFull PCMRecordHeadStep PCMTraceDims ConePack
open PCMLiteralLanes1066 PCMFairScan1065 PCMSquareOrdinal1065
open PCMLCCSourceBridge PCMCanonicalLaneProblem PCMCanonicalLaneLCC
open FiniteFairIndices SourceCodeBudget SourceStageAdequacy DynamicStages SourceLCC
open Loader ControllerFoldNative PCMPermitTableAlgebra
abbrev U (n:Nat):Word:=List.replicate n true

def actualStage (N:LiteralLanes)(p:Nat×Nat)(x:Word):Stage:=
  stageOf (familyAt p.1) (laneH p.2) ((N.R p).negativeCode x) x

def literalStageInput (p:Nat×Nat)(x:Word):Word:=encode [U p.1,U p.2,x]

structure StageKernel (N:LiteralLanes) where
  ready : Word→Bool
  output : Word→Word
  ready_rep : BRep ready
  output_rep : WRep output
  exact : ∀ m p,ready (literalStageInput p (physical m))=true →
    output (literalStageInput p (physical m))=stageWord (actualStage N p (physical m))
  eventual : ∀ p,∃ M,∀ m≥M,ready (literalStageInput p (physical m))=true

def pairFields (w:Word):Word:=PCMNativeUnpair1065.encoded (entry (left w).length).1 (entry (left w).length).2
theorem pairFields_rep:WRep pairFields:=
  wordComp (fun x:Word=>PCMNativeUnpair1065.encoded (entry x.length).1 (entry x.length).2) left entry_native PCMLeft.left_rep
def pairField (j:Nat)(w:Word):Word:=nth j (pairFields w)
theorem pairField_rep (j:Nat):WRep (pairField j):=
  wordComp (nth j) pairFields (nth_rep j) pairFields_rep
def rowCoordinate (w:Word):Word:=right (right w)
theorem rowCoordinate_rep:WRep rowCoordinate:=wordComp right right PCMRight.right_rep PCMRight.right_rep
def rowInput:Word→Word:=packFields [pairField 0,pairField 1,rowCoordinate]
theorem rowInput_rep:WRep rowInput:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact pairField_rep _
  · exact pairField_rep _
  · exact rowCoordinate_rep

theorem rowInput_exact (x:Word)(k j:Nat):
    rowInput (pairRaw (U j) (PCMFairScan1065.input x k))=literalStageInput (entry j) x:=by
  let w:=pairRaw (U j) (PCMFairScan1065.input x k)
  have hP:pairFields w=PCMNativeUnpair1065.encoded (entry j).1 (entry j).2:=by
    unfold pairFields w
    rw [left_pair]
    simp [U]
  have h0:pairField 0 w=U (entry j).1:=by rw [pairField,hP];exact nth_encode _ _ (by simp)
  have h1:pairField 1 w=U (entry j).2:=by rw [pairField,hP];exact nth_encode _ _ (by simp)
  have hX:rowCoordinate w=x:=by simp [rowCoordinate,w,PCMFairScan1065.input,right_pair]
  unfold rowInput packFields literalStageInput
  change encode ([pairField 0,pairField 1,rowCoordinate].map fun f=>f w)=_
  simp [h0,h1,hX]

def readyRow {N:LiteralLanes}(K:StageKernel N)(w:Word):Bool:=K.ready (rowInput w)
def outputRow {N:LiteralLanes}(K:StageKernel N)(w:Word):Word:=K.output (rowInput w)
theorem readyRow_rep {N:LiteralLanes}(K:StageKernel N):BRep (readyRow K):=
  PCMBooleanComp.boolComp K.ready rowInput K.ready_rep rowInput_rep
theorem outputRow_rep {N:LiteralLanes}(K:StageKernel N):WRep (outputRow K):=
  wordComp K.output rowInput K.output_rep rowInput_rep

def count (w:Word):Word:=unaryOf (mulWord left left) w
theorem count_rep:WRep count:=unaryOf_rep _ (mulWord_rep _ _ PCMLeft.left_rep PCMLeft.left_rep)
theorem count_exact (x:Word)(k:Nat):count (PCMFairScan1065.input x k)=U (k*k):=by
  unfold count unaryOf PCMFairScan1065.input
  rw [mulWord_len,left_pair]
  simp [U]
def cap (w:Word):Word:=predWord (count w)
theorem cap_rep:WRep cap:=wordComp predWord count predWord_rep count_rep
theorem cap_len (x:Word)(k:Nat):(cap (PCMFairScan1065.input x k)).length=k*k-1:=by
  rw [cap,count_exact,predWord_tail,List.length_tail]
  simp [U]
def zero (w:Word):Bool:=eqConst [] (left w)
theorem zero_rep:BRep zero:=PCMBooleanComp.boolComp (eqConst []) left (eqConst_rep []) PCMLeft.left_rep
theorem zero_exact (x:Word)(k:Nat):zero (PCMFairScan1065.input x k)=true ↔ k=0:=by
  simp [zero,PCMFairScan1065.input,left_pair,U,eqConst]

def prefixReady {N:LiteralLanes}(K:StageKernel N)(w:Word):Bool:=
  zero w || allOf (readyRow K) cap id w
theorem prefixReady_rep {N:LiteralLanes}(K:StageKernel N):BRep (prefixReady K):=
  PCMBooleanClosure.disjunction _ _ zero_rep
    (allOf_rep PCMPermitTableFull.table _ _ _ (readyRow_rep K) cap_rep PCMIdentity.identity_rep)

def stageTable {N:LiteralLanes}(K:StageKernel N)(w:Word):Word:=
  if zero w then encode [] else tableOf (outputRow K) cap id w
theorem stageTable_rep {N:LiteralLanes}(K:StageKernel N):WRep (stageTable K):=
  PCMConditionalWord.ifWord_rep _ _ _ zero_rep (ProducerBasic.const_rep _)
    (tableOf_rep PCMPermitTableFull.table _ _ _ (outputRow_rep K) cap_rep PCMIdentity.identity_rep)

theorem prefixReady_exact {N:LiteralLanes}(K:StageKernel N)(x:Word)(k:Nat):
    prefixReady K (PCMFairScan1065.input x k)=true ↔
    ∀ p∈squarePrefix k,K.ready (literalStageInput p x)=true:=by
  rw [prefixReady,Bool.or_eq_true,zero_exact,allOf_exact,cap_len]
  by_cases hk:k=0
  · subst k
    simp [squarePrefix]
  · simp only [hk,false_or,id_eq]
    have hpos:0<k*k:=Nat.mul_pos (by omega) (by omega)
    constructor
    · intro h p hp
      obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hp
      have hi':i<k*k:=by rwa [square_length] at hi
      have hEq:entry i=p:=by
        have hh:=square_get k i hi'
        rw [List.getElem?_eq_getElem hi,he] at hh
        exact (Option.some.inj hh).symm
      have hR:=h i (by omega)
      change K.ready (rowInput (pairRaw (U i) (PCMFairScan1065.input x k)))=true at hR
      rw [rowInput_exact,hEq] at hR
      exact hR
    · intro h i hi
      have hi':i<k*k:=by omega
      have hh:=square_get k i hi'
      have hp:entry i∈squarePrefix k:=List.mem_of_getElem? hh
      change K.ready (rowInput (pairRaw (U i) (PCMFairScan1065.input x k)))=true
      rw [rowInput_exact]
      exact h _ hp

theorem table_exact {N:LiteralLanes}(K:StageKernel N)(m k:Nat)
    (h:prefixReady K (PCMFairScan1065.input (physical m) k)=true):
    stageTable K (PCMFairScan1065.input (physical m) k)=
      stagesWord (SourceCodeBudget.stages familyAt laneH N.R (squarePrefix k) (physical m)):=by
  have hReady:∀ p∈squarePrefix k,K.ready (literalStageInput p (physical m))=true:=
    (prefixReady_exact K _ _).mp h
  unfold stageTable
  by_cases hk:k=0
  · subst k
    rw [if_pos ((zero_exact _ _).mpr rfl)]
    rfl
  · rw [if_neg (fun he=>hk ((zero_exact _ _).mp he)),tableOf_exact,cap_len]
    have hpos:0<k*k:=Nat.mul_pos (by omega) (by omega)
    rw [show k*k-1+1=k*k by omega]
    unfold stagesWord SourceCodeBudget.stages
    congr 1
    simp only [List.map_map,id_eq]
    apply List.ext_getElem
    · simp [square_length]
    · intro i hi hi'
      have hi0:i<k*k:=by simpa using hi
      have hi1:i<(squarePrefix k).length:=by simpa using hi'
      have hh:=square_get k i hi0
      rw [List.getElem?_eq_getElem hi1] at hh
      have hp:(squarePrefix k)[i]=entry i:=Option.some.inj hh
      rw [List.getElem_map,List.getElem_range,List.getElem_map,hp]
      change K.output (rowInput (pairRaw (U i) (PCMFairScan1065.input (physical m) k)))=_
      rw [rowInput_exact,K.exact _ _ (hReady _ (List.mem_of_getElem? (square_get k i hi0)))]
      rfl

def foldParams {N:LiteralLanes}(K:StageKernel N):Word→Word:=packFields [stageTable K,count]
theorem foldParams_rep {N:LiteralLanes}(K:StageKernel N):WRep (foldParams K):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact stageTable_rep _
  · exact count_rep
def foldArg {N:LiteralLanes}(K:StageKernel N)(w:Word):Word:=pairRaw (count w) (foldParams K w)
theorem foldArg_rep {N:LiteralLanes}(K:StageKernel N):WRep (foldArg K):=
  PCMPairFull.pair _ _ count_rep (foldParams_rep K)

theorem foldArg_exact {N:LiteralLanes}(K:StageKernel N)(m k:Nat)
    (h:prefixReady K (PCMFairScan1065.input (physical m) k)=true):
    foldArg K (PCMFairScan1065.input (physical m) k)=
      pairRaw (U (SourceCodeBudget.stages familyAt laneH N.R (squarePrefix k) (physical m)).length)
        (params (SourceCodeBudget.stages familyAt laneH N.R (squarePrefix k) (physical m))) :=by
  have hL:(SourceCodeBudget.stages familyAt laneH N.R (squarePrefix k) (physical m)).length=k*k:=by
    simp [SourceCodeBudget.stages,square_length]
  unfold foldArg foldParams packFields params
  simp [count_exact,table_exact K m k h,hL]
  rfl

theorem actualStages_legal (N:LiteralLanes)(ps:List (Nat×Nat))(x:Word):
    ∀ s∈SourceCodeBudget.stages familyAt laneH N.R ps x,legalStage s:=by
  intro s hs
  obtain ⟨p,hp,rfl⟩:=List.mem_map.mp hs
  exact DynamicPositive.stage_legal _ _ _ _ (familyAt p.1).legal (laneH p.2).legal ((N.R p).legal x)

theorem eventual_list {N:LiteralLanes}(K:StageKernel N)(ps:List (Nat×Nat)):
    ∃ M,∀ m≥M,∀ p∈ps,K.ready (literalStageInput p (physical m))=true:=by
  induction ps with
  | nil=>exact ⟨0,by simp⟩
  | cons p ps ih=>
    obtain ⟨M,hM⟩:=K.eventual p
    obtain ⟨L,hL⟩:=ih
    refine ⟨max M L,?_⟩
    intro m hm a ha
    rcases List.mem_cons.mp ha with rfl|ha
    · exact hM m ((Nat.le_max_left _ _).trans hm)
    · exact hL m ((Nat.le_max_right _ _).trans hm) a ha

theorem candidate_of_stageKernel (N:LiteralLanes)(K:StageKernel N):
    Nonempty (PCMLiteralLanes1066.Candidate N):=by
  obtain ⟨f,hf,he⟩:=ControllerFoldNative.full_fold_rep false
  refine ⟨⟨prefixReady K,fun w=>f (foldArg K w),prefixReady_rep K,
    wordComp f (foldArg K) hf (foldArg_rep K),?_,?_,?_⟩⟩
  · intro x
    exact (prefixReady_exact K x 0).mpr (by simp [squarePrefix])
  · intro m k h
    change f (foldArg K (PCMFairScan1065.input (physical m) k))=_
    rw [foldArg_exact K m k h]
    let ss:=SourceCodeBudget.stages familyAt laneH N.R (squarePrefix k) (physical m)
    exact he ss (actualStages_legal _ _ _)
  · intro k
    obtain ⟨M,hM⟩:=eventual_list K (squarePrefix k)
    exact ⟨M,fun m hm=>(prefixReady_exact K _ _).mpr (hM m hm)⟩

#print axioms rowInput_rep
#print axioms rowInput_exact
#print axioms readyRow_rep
#print axioms outputRow_rep
#print axioms count_rep
#print axioms count_exact
#print axioms cap_len
#print axioms prefixReady_rep
#print axioms stageTable_rep
#print axioms prefixReady_exact
#print axioms table_exact
#print axioms foldArg_rep
#print axioms foldArg_exact
#print axioms actualStages_legal
#print axioms eventual_list
#print axioms candidate_of_stageKernel
end ATG.PaperII.PCMControllerCandidate1066
