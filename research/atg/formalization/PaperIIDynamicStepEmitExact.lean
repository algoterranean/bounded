import PaperIIDynamicStepFieldsExact
set_option maxHeartbeats 300000
set_option maxRecDepth 2500
namespace ATG.PaperII.DynamicStepEmit
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose
open PCMRecordMeasuredRule PCMRecordTransition PCMRecordHeadStep PCMRecordLengthOrder
open PCMRecordCanonical PCMRecordTapeCells PCMWireFields ConePack
open CanonicalClockNative (U)
open DynamicRowEmit
open Loader (Legal markedCode serialize_exact)

theorem activeRow_exact (A:Code) (F:Word) (T:Nat) (c:Config) (hA:Legal .decision A)
    (hc:LocalShape .decision A.q F.length T c) (hs:c.state<A.q):
    activeRow (rowData A F T c)=
      encode (physicalFields (encodeWire .decision A.q F.length T (applyRow .decision F c (actualRule .decision A F c)))) :=by
  let w:=rowData A F T c
  let r:=actualRule .decision A F c
  obtain ⟨hS,hI,hH,hT⟩:=successor_fields A F T c hA hc hs
  change newState w=oneHot (A.q+2) r.dest at hS
  change newInput w=oneHot (F.length+2) (moveInput F.length c.inputHead (r.actions.getD 5 1)) at hI
  let heads := (List.range 5).map (fun j=>oneHot (T+1) (moveHead (c.workHeads.getD j 0) (r.actions.getD (6+j) 1)))
  let cells := (List.range 5).map (fun j=>flatTrit ((c.workCells.getD j []).set (c.workHeads.getD j 0) (r.actions.getD j 0)))
  have hHM : (List.range 5).map (fun j=>newHead j w)=heads :=by
    apply List.map_congr_left
    intro j hj
    exact hH j (List.mem_range.mp hj)
  have hTM : (List.range 5).map (fun j=>newTape j w)=cells :=by
    apply List.map_congr_left
    intro j hj
    exact hT j (List.mem_range.mp hj)
  let result := [oneHot (A.q+2) r.dest,oneHot (F.length+2) (moveInput F.length c.inputHead (r.actions.getD 5 1))]++
    heads++cells++[[],[]]
  have hL:fieldFunctions.map (fun f=>f w)=result:=by
    unfold fieldFunctions result
    simp only [List.map_append,List.map_cons,List.map_nil,List.map_map,Function.comp_def]
    rw [hS,hI,hHM,hTM]
  have hR:physicalFields (encodeWire .decision A.q F.length T (applyRow .decision F c r))=result:=by
    unfold result heads cells
    simp only [physicalFields,encodeWire,applyRow,tapes,List.map_map,Function.comp_def,flatTrit,List.flatMap_def]
    rfl
  change encode (fieldFunctions.map (fun f=>f w))=
    encode (physicalFields (encodeWire .decision A.q F.length T (applyRow .decision F c r)))
  exact congrArg encode (hL.trans hR.symm)

/-- Actual emitted successor of a legal variable decision code, on a
physical well-shaped row. All 12 successor fields are computed from
the literal old fields and selected actual row; terminal is frozen. -/
theorem emit_exact (A:Code) (F:Word) (T:Nat) (c:Config) (hA:Legal .decision A)
    (hc:LocalShape .decision A.q F.length T c):
    emit (rowData A F T c)=encode (physicalFields (encodeWire .decision A.q F.length T (step .decision (some A) F c))) :=by
  unfold emit
  by_cases h:c.state<A.q
  · rw [if_pos ((live_exact _ _ _ _ hc).mpr h)]
    simp only [step,h,if_true]
    exact activeRow_exact _ _ _ _ hA hc h
  · have hB:live (rowData A F T c)=false:=Bool.eq_false_iff.mpr (fun he=>h ((live_exact _ _ _ _ hc).mp he))
    rw [hB]
    simp only [Bool.false_eq_true,if_false,step,h,if_false]
    exact nth_encode _ _ (by simp)

#print axioms actualRule_good
#print axioms selected_fields
#print axioms activeRow_exact
#print axioms emit_exact
end ATG.PaperII.DynamicStepEmit
