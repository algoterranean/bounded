import PaperIISourceGuardedIteration
import PaperIIDynamicChronology
import PaperIIDynamicStepInputExact
set_option maxHeartbeats 700000
namespace ATG.PaperII.DynamicConfigIndex
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open DynamicStepEmit PCMWireFields PCMRecordTransition ConePack
open CanonicalClockNative (U)
open CanonicalRecords FairProducer
open Loader (Legal markedCode serialize_exact serialize_length)
open SourceGuardedIteration
noncomputable section

def params (A:Code)(F:Word)(B:Nat):Word:=encode [markedCode .decision A,F,U B]
def configAt (A:Code)(F:Word)(B i:Nat):Config:=
  cfgAt A F B i
def encodedRow (A:Code)(F:Word)(B i:Nat):Word:=
  rowAt A F B i
def query (A:Code)(F:Word)(B i:Nat):Word:=encode [markedCode .decision A,F,U B,U i]

def initState : Word→Word:=packFields [nth 0,nth 1,nth 2,initialRow]
theorem initState_rep:WRep initState:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact nth_rep 0
  · exact nth_rep 1
  · exact nth_rep 2
  · exact initialRow_rep

def stepState : Word→Word:=packFields [nth 0,nth 1,nth 2,emit]
theorem stepState_rep:WRep stepState:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact nth_rep 0
  · exact nth_rep 1
  · exact nth_rep 2
  · exact emit_rep

theorem initState_exact (A:Code)(F:Word)(B:Nat)(hA:Legal .decision A):
    initState (params A F B)=rowData A F B (configAt A F B 0):=by
  unfold initState packFields params
  simp only [List.map_cons,List.map_nil]
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp),
    initialRow_exact _ _ _ hA]
  try rfl

def EmitExact:Prop:=∀ (A:Code)(F:Word)(B:Nat)(c:Config),Legal .decision A→
  LocalShape .decision A.q F.length B c→
  emit (rowData A F B c)=encode (physicalFields (encodeWire .decision A.q F.length B (step .decision (some A) F c)))

theorem stepState_exact (H:EmitExact)(A:Code)(F:Word)(B:Nat)(c:Config)
    (hA:Legal .decision A)(hc:LocalShape .decision A.q F.length B c):
    stepState (rowData A F B c)=rowData A F B (step .decision (some A) F c):=by
  unfold stepState packFields
  simp only [List.map_cons,List.map_nil]
  rw [rowData_field _ _ _ _ 0 (by decide),rowData_field _ _ _ _ 1 (by decide),
    rowData_field _ _ _ _ 2 (by decide),H A F B c hA hc]
  try rfl

theorem configShape (A:Code)(F:Word)(B i:Nat)(hA:Legal .decision A)(hi:i≤B):
    LocalShape .decision A.q F.length B (configAt A F B i):=
  cfgAt_shape A F B i hA hi

theorem actual_recurrence (H:EmitExact)(A:Code)(F:Word)(B i:Nat)(hA:Legal .decision A)(hi:i≤B):
    recurrence initState stepState (params A F B) i=rowData A F B (configAt A F B i):=by
  induction i with
  | zero=>exact initState_exact _ _ _ hA
  | succ i ih=>
    rw [recurrence,ih (by omega),stepState_exact H _ _ _ _ hA (configShape _ _ _ _ hA (by omega))]
    try rfl

theorem rowData_bound (A:Code)(F:Word)(B i:Nat)(hA:Legal .decision A)(hi:i≤B):
    (rowData A F B (configAt A F B i)).length≤((params A F B).length+2)^7:=by
  let p:=(params A F B).length
  let b:=p+2
  let row:=rowAt A F B i
  have hrow:row.length≤15*p:=rowAt_linear A F B i hA hi
  have hp:p=2*((markedCode .decision A).length+F.length+B)+7:=paramLength A F B
  have hData:(rowData A F B (configAt A F B i)).length=p+2*row.length+2:=by
    unfold rowData
    change (encode [markedCode .decision A,F,U B,row]).length=_
    rw [ConePack.encode_exact,hp]
    simp [U] <;> omega
  have hSize:(rowData A F B (configAt A F B i)).length≤64*b:=by
    rw [hData]
    dsimp [b]
    omega
  have hb:2≤b:=by dsimp [b];omega
  have hp6:64≤b^6:=(show 64≤2^6 by decide).trans (Nat.pow_le_pow_left hb _)
  have hpow:64*b≤b^7:=by rw [show (7:Nat)=6+1 by decide,Nat.pow_succ];exact Nat.mul_le_mul_right b hp6
  exact hSize.trans hpow

def queryParams : Word→Word:=packFields [nth 0,nth 1,nth 2]
theorem queryParams_rep:WRep queryParams:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl <;> exact nth_rep _
theorem queryParams_exact (A:Code)(F:Word)(B i:Nat):
    queryParams (query A F B i)=params A F B:=by
  unfold queryParams packFields query params
  simp only [List.map_cons,List.map_nil]
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  try rfl
def queryInput (w:Word):Word:=pairRaw (nth 3 w) (queryParams w)
theorem queryInput_rep:WRep queryInput:=PCMPairFull.pair _ _ (nth_rep 3) queryParams_rep
theorem queryInput_exact (A:Code)(F:Word)(B i:Nat):
    queryInput (query A F B i)=pairRaw (U i) (params A F B):=by
  unfold queryInput
  rw [queryParams_exact,show nth 3 (query A F B i)=U i from nth_encode _ _ (by simp)]

/-- Exact ordinary native bounded configuration-at-index function on the
four supplied fields. The cap guard applies to arbitrary malformed raw
input too; on actual legal chronology up to B, it provably never cuts. -/
theorem configIndex_native (H:EmitExact):
    ∃ f:Word→Word,WRep f ∧ ∀ A F B i,Legal .decision A→i≤B→f (query A F B i)=encodedRow A F B i:=by
  obtain ⟨g,hg,eg⟩:=guarded_iteration_exact 7 initState stepState initState_rep stepState_rep
  refine ⟨fun w=>nth 3 (g (queryInput w)),wordComp (nth 3) _ (nth_rep 3) (wordComp g queryInput hg queryInput_rep),?_⟩
  intro A F B i hA hi
  change nth 3 (g (queryInput (query A F B i)))=_
  rw [queryInput_exact]
  have ht:∀ j ≤ i,(recurrence initState stepState (params A F B) j).length≤((params A F B).length+2)^7:=by
    intro j hj
    rw [actual_recurrence H _ _ _ _ hA (by omega)]
    exact rowData_bound _ _ _ _ hA (by omega)
  have he:=eg i (params A F B) ht
  change g (pairRaw (U i) (params A F B))=_ at he
  rw [he,actual_recurrence H _ _ _ _ hA hi,rowData_field _ _ _ _ 3 (by decide)]
  try rfl

#print axioms initState_rep
#print axioms stepState_rep
#print axioms configShape
#print axioms actual_recurrence
#print axioms rowData_bound
#print axioms configIndex_native
end
end ATG.PaperII.DynamicConfigIndex
