import PaperIIDynamicStepEmit
import PaperIICanonicalTraceCropExact
set_option maxHeartbeats 600000
namespace ATG.PaperII.DynamicStepEmit
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMRecordMeasuredRule PCMRecordTransition PCMRecordHeadStep PCMRecordLengthOrder
open PCMRecordCanonical PCMRecordTapeCells PCMWireFields ConePack
open CanonicalClockNative (U)
open Loader (Legal markedCode serialize_exact)

def rowData (A:Code) (F:Word) (T:Nat) (c:Config):Word:=
  encode [markedCode .decision A,F,U T,encode (physicalFields (encodeWire .decision A.q F.length T c))]

theorem rowData_field (A:Code) (F:Word) (T:Nat) (c:Config) (j:Nat) (hj:j<4):
    nth j (rowData A F T c)=[markedCode .decision A,F,U T,encode (physicalFields (encodeWire .decision A.q F.length T c))].getD j []:=by
  rw [rowData,nth_encode _ _ (by simpa using hj),List.getD_eq_getElem?_getD,List.getElem?_eq_getElem (by simpa using hj)]
  rfl

theorem rowData_oldFields (A:Code) (F:Word) (T:Nat) (c:Config)
    (hc:LocalShape .decision A.q F.length T c):
    let w:=rowData A F T c
    oldField 0 w=oneHot (A.q+2) c.state ∧ oldField 1 w=oneHot (F.length+2) c.inputHead ∧
    (∀ j<5,oldHead j w=oneHot (T+1) (c.workHeads.getD j 0)) ∧
    (∀ j<5,oldTape j w=flatTrit (c.workCells.getD j [])) :=by
  intro w
  have h3:nth 3 w=encode (physicalFields (encodeWire .decision A.q F.length T c)):=nth_encode _ _ (by simp)
  let hd:=fun j=>c.workHeads.getD j 0
  let cl:=fun j=>c.workCells.getD j []
  have hHeads:c.workHeads=[hd 0,hd 1,hd 2,hd 3,hd 4]:=CanonicalTraceCrop.fiveList _ _ hc.headsLen
  have hCells:c.workCells=[cl 0,cl 1,cl 2,cl 3,cl 4]:=CanonicalTraceCrop.fiveList _ _ hc.cellsLen
  have hphys:physicalFields (encodeWire .decision A.q F.length T c)=
    [oneHot (A.q+2) c.state,oneHot (F.length+2) c.inputHead,
     oneHot (T+1) (hd 0),oneHot (T+1) (hd 1),oneHot (T+1) (hd 2),oneHot (T+1) (hd 3),oneHot (T+1) (hd 4),
     flatTrit (cl 0),flatTrit (cl 1),flatTrit (cl 2),flatTrit (cl 3),flatTrit (cl 4),[],[]]:=by
    simp only [physicalFields,encodeWire]
    rw [hHeads,hCells]
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [oldField,h3,hphys,nth_encode _ _ (by simp)]
    rfl
  · rw [oldField,h3,hphys,nth_encode _ _ (by simp)]
    rfl
  · intro j hj
    unfold oldHead oldField
    rw [h3,hphys,nth_encode _ _ (by simp;omega)]
    interval_cases j <;> rfl
  · intro j hj
    unfold oldTape oldField
    rw [h3,hphys,nth_encode _ _ (by simp;omega)]
    interval_cases j <;> rfl

theorem measurement_exact (A:Code) (F:Word) (T:Nat) (c:Config)
    (hA:Legal .decision A) (hc:LocalShape .decision A.q F.length T c):
    measurementInput (rowData A F T c)=measurementRecord .decision A.q T F c (A.rows.map (codeRecord A.q)) :=by
  let w:=rowData A F T c
  obtain ⟨hs,hi,hh,ht⟩:=rowData_oldFields A F T c hc
  have h1:nth 1 w=F:=nth_encode _ _ (by simp)
  have h0:nth 0 w=markedCode .decision A:=nth_encode _ _ (by simp)
  have htable:codeTable w=encode (A.rows.map (codeRecord A.q)):=by
    rw [codeTable,h0,PCMCodeTable.rows_exact .decision _ _ (serialize_exact .decision A hA)]
  unfold measurementInput packFields measurementFns measurementRecord
  simp only [List.map_append,List.map_cons,List.map_nil]
  rw [h1,hs,hi,htable]
  apply congrArg encode
  have H:(List.range 5)=[0,1,2,3,4]:=rfl
  rw [H]
  simp only [List.flatMap_cons,List.flatMap_nil,List.cons_append,List.nil_append,List.map_cons,List.map_nil]
  rw [hh 0 (by decide),ht 0 (by decide),hh 1 (by decide),ht 1 (by decide),hh 2 (by decide),ht 2 (by decide),
    hh 3 (by decide),ht 3 (by decide),hh 4 (by decide),ht 4 (by decide)]
  rfl

theorem selected_exact (A:Code) (F:Word) (T:Nat) (c:Config) (hA:Legal .decision A)
    (hc:LocalShape .decision A.q F.length T c) (hs:c.state<A.q):
    selected (rowData A F T c)=codeRecord A.q (actualRule .decision A F c):=by
  rw [selected,measurement_exact _ _ _ _ hA hc]
  exact measured_actualRule .decision T _ _ _ _ (serialize_exact .decision A hA) hc hs

theorem live_exact (A:Code) (F:Word) (T:Nat) (c:Config) (hc:LocalShape .decision A.q F.length T c):
    live (rowData A F T c)=true ↔ c.state<A.q :=by
  let w:=rowData A F T c
  have h0:oldField 0 w=oneHot (A.q+2) c.state:=(rowData_oldFields A F T c hc).1
  have hq:(qWord w).length=A.q:=by
    simp [qWord,h0,predWord_tail,oneHot_length]
  have hc':c.state<A.q+2:=by have :=hc.state;omega
  have hs:(stateNext w).length=c.state+1:=by
    simp [stateNext,stateIndex,h0,oneHot_findIdx hc']
  rw [live,lenLE_exact,hq,hs]
  omega

#print axioms rowData_oldFields
#print axioms measurement_exact
#print axioms selected_exact
#print axioms live_exact
end ATG.PaperII.DynamicStepEmit
