import PaperIIDynamicStepInputExact
set_option maxHeartbeats 500000
set_option maxRecDepth 2500
namespace ATG.PaperII.DynamicStepEmit
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMRecordMeasuredRule PCMRecordTransition PCMRecordHeadStep PCMRecordLengthOrder
open PCMRecordCanonical PCMRecordTapeCells PCMWireFields ConePack
open CanonicalClockNative (U)
open DynamicRowEmit
open Loader (Legal markedCode serialize_exact)

theorem actualRule_good (A:Code) (F:Word) (T:Nat) (c:Config) (hA:Legal .decision A)
    (hc:LocalShape .decision A.q F.length T c) (hs:c.state<A.q):
    rowOK .decision A.q (actualRule .decision A F c)=true:=by
  exact (rowOK_iff _ _ _).mpr (actualRule_legal (serialize_exact .decision A hA) hs (scannedWork_good _ _ _ _ _ hc))

theorem selected_fields (A:Code) (F:Word) (T:Nat) (c:Config) (hA:Legal .decision A)
    (hc:LocalShape .decision A.q F.length T c) (hs:c.state<A.q):
    let r:=actualRule .decision A F c
    let w:=rowData A F T c
    dest w=beBits (width A.q) r.dest ∧
      ∀ j<11,act j w=beBits 2 (r.actions.getD j 0) :=by
  intro r w
  have hsel:selected w=codeRecord A.q r:=selected_exact _ _ _ _ hA hc hs
  have hgood:=actualRule_good _ _ _ _ hA hc hs
  have hlen:r.actions.length=11:=(rowOK_iff _ _ _).mp hgood |>.2.1
  refine ⟨?_,?_⟩
  · rw [dest,hsel,dest_nth]
  · intro j hj
    rw [act,hsel,action_nth _ _ _ (by omega)]

theorem successor_fields (A:Code) (F:Word) (T:Nat) (c:Config) (hA:Legal .decision A)
    (hc:LocalShape .decision A.q F.length T c) (hs:c.state<A.q):
    let w:=rowData A F T c
    let r:=actualRule .decision A F c
    newState w=oneHot (A.q+2) r.dest ∧
    newInput w=oneHot (F.length+2) (moveInput F.length c.inputHead (r.actions.getD 5 1)) ∧
    (∀ j<5,newHead j w=oneHot (T+1) (moveHead (c.workHeads.getD j 0) (r.actions.getD (6+j) 1))) ∧
    (∀ j<5,newTape j w=flatTrit ((c.workCells.getD j []).set (c.workHeads.getD j 0) (r.actions.getD j 0))) :=by
  let w:=rowData A F T c
  let r:=actualRule .decision A F c
  have hgood:rowOK .decision A.q r=true:=actualRule_good _ _ _ _ hA hc hs
  have hlen:r.actions.length=11:=(rowOK_iff _ _ _).mp hgood |>.2.1
  have hd:r.dest≤A.q+1:=(rowOK_iff _ _ _).mp hgood |>.1
  obtain ⟨ho,hin,hh,ht⟩:=rowData_oldFields A F T c hc
  obtain ⟨hdest,hact⟩:=selected_fields A F T c hA hc hs
  have hS:newState w=oneHot (A.q+2) r.dest:=by
    rw [newState,ho,hdest,stateEmit_exact _ _ _ hd]
  have hI:newInput w=oneHot (F.length+2) (moveInput F.length c.inputHead (r.actions.getD 5 1)):=by
    rw [newInput,hin,hact 5 (by decide)]
    have hi:c.inputHead<(F.length+1)+1:=by exact hc.input
    have hm: r.actions.getD 5 0<3:=act_bound _ _ _ hgood _
    have he:=headMove_exact true (F.length+1) c.inputHead (r.actions.getD 5 0) hi hm
    simp only [if_true] at he
    rw [he,act_getD _ _ 0 1 (by omega:5<r.actions.length)]
    rfl
  have hH (j:Nat) (hj:j<5):
      newHead j w=oneHot (T+1) (moveHead (c.workHeads.getD j 0) (r.actions.getD (6+j) 1)):=by
    rw [newHead,hh j hj,hact _ (by omega)]
    have hi:=hc.head j hj
    have hm:=act_bound _ _ _ hgood (6+j)
    rw [headMove_exact false T _ _ hi hm]
    simp only [Bool.false_eq_true,if_false]
    rw [act_getD _ _ 0 1 (by omega:6+j<r.actions.length)]
  have hT (j:Nat) (hj:j<5):
      newTape j w=flatTrit ((c.workCells.getD j []).set (c.workHeads.getD j 0) (r.actions.getD j 0)):=by
    unfold newTape writeRecord packFields
    simp only [List.map_cons,List.map_nil]
    rw [hh j hj,ht j hj,hact j (by omega),←hc.cells j hj]
    exact tapeWrite_exact _ _ _ (by rw [hc.cells j hj];exact hc.head j hj)
  exact ⟨hS,hI,hH,hT⟩

#print axioms actualRule_good
#print axioms selected_fields
#print axioms successor_fields
end ATG.PaperII.DynamicStepEmit
