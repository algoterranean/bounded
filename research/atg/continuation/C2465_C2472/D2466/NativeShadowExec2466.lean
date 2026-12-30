import NativeShadowRead2466
import PaperIIDynamicConfigIndexFull
import SearchShadowValue2463
import ShadowSerialize2467
namespace ATG.PaperII.NativeShadowRead2466
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMWordCompFull PCMRecordHeadStep PCMRecordSlices PCMRecordHot PCMRecordTapeCells PCMRecordCompose
open CanonicalClockNative (U)
open ConePack SearchShadow2463 DynamicConfigIndex DynamicTraceAssembly
open FairProducer (iterate iterate_inv)
noncomputable section
set_option maxHeartbeats 350000
set_option maxRecDepth 10000

def rowShadowQuery : Word→Word:=packFields [fun w=>SearchShadow2467.serialize (nth 0 w),nth 1,nth 2,nth 2]
theorem rowShadowQuery_rep:WRep rowShadowQuery:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact wordComp SearchShadow2467.serialize (nth 0) SearchShadow2467.serialize_rep (nth_rep 0)
  · exact nth_rep 1
  · exact nth_rep 2
  · exact nth_rep 2

def input (C:Code)(F:Word)(T:Nat):Word:=encode [markedCode .search C,F,U T]
theorem rowShadowQuery_exact (C:Code)(F:Word)(T:Nat)(hC:Legal .search C):
    rowShadowQuery (input C F T)=query (shadowCode C) F T T:=by
  unfold rowShadowQuery packFields input query
  simp only [List.map_cons,List.map_nil]
  rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
  change encode [SearchShadow2467.serialize (markedCode .search C),F,U T,U T]=_
  rw [SearchShadow2467.serialize_exact _ hC]

def finalRow (f:Word→Word) (w:Word):Word:=f (rowShadowQuery w)
theorem finalRow_rep (f:Word→Word)(hf:WRep f):WRep (finalRow f):=wordComp f rowShadowQuery hf rowShadowQuery_rep

def acceptFlag (f:Word→Word) (w:Word):Bool:=
  eqW (fun w=>statePos (finalRow f w)) (fun w=>PCMCodeShape.qWord (nth 0 (rowShadowQuery w))) w
theorem acceptFlag_rep (f:Word→Word)(hf:WRep f):BRep (acceptFlag f):=
  eqW_rep (fun w=>statePos (finalRow f w)) (fun w=>PCMCodeShape.qWord (nth 0 (rowShadowQuery w))) (wordComp statePos (finalRow f) statePos_rep (finalRow_rep _ hf))
    (wordComp PCMCodeShape.qWord (fun w=>nth 0 (rowShadowQuery w)) PCMCodeShape.qWord_rep (wordComp (nth 0) rowShadowQuery (nth_rep 0) rowShadowQuery_rep))

def runOutput (f:Word→Word) (w:Word):Word:=
  if acceptFlag f w then readOutput (finalRow f w) else []
theorem runOutput_rep (f:Word→Word)(hf:WRep f):WRep (runOutput f):=
  PCMConditionalWord.ifWord_rep (acceptFlag f) (fun w=>readOutput (finalRow f w)) (fun _=>[]) (acceptFlag_rep _ hf)
    (wordComp readOutput (finalRow f) readOutput_rep (finalRow_rep _ hf)) (ProducerBasic.const_rep [])

theorem row_shadow_exact (C:Code)(F:Word)(T:Nat)(hC:Legal .search C)
    (f:Word→Word)(hf:ActualRowAt f):
    let c:=iterate (step .search (some C) F) (initial .search (some C) T) T
    finalRow f (input C F T)=encode (PCMWireFields.physicalFields
      (encodeWire .decision (shadowCode C).q F.length T (shadowConfig T c))):=by
  dsimp only
  rw [finalRow,rowShadowQuery_exact _ _ _ hC]
  change f (atQuery (shadowCode C) F T T)=_
  rw [hf _ _ _ _ (shadowCode_legal _ hC) le_rfl]
  change encode (PCMWireFields.physicalFields (encodeWire .decision _ _ _
    (iterate (step .decision (some (shadowCode C)) F) (initial .decision (some (shadowCode C)) T) T)))=_
  rw [shadow_run _ _ _ _ hC le_rfl]

theorem shadow_field_extract (C:Code)(F:Word)(T:Nat)(c:Config)(w:Word)
    (ho:c.output.length≤T)(hstate:c.state<C.q+2)
    (hrow:w=encode (PCMWireFields.physicalFields (encodeWire .decision (shadowCode C).q F.length T (shadowConfig T c)))):
    statePos w=U c.state ∧ readOutput w=c.output :=by
  have hhead:nth 4 w=oneHot (T+1) c.output.length:=by
    rw [hrow,nth_encode _ _ (by simp [PCMWireFields.physicalFields,encodeWire,shadowConfig])]
    simp [PCMWireFields.physicalFields,encodeWire,shadowConfig]
    try rfl
  have hcell:nth 9 w=flatTrit (outCells T c.output):=by
    rw [hrow,nth_encode _ _ (by simp [PCMWireFields.physicalFields,encodeWire,shadowConfig])]
    simp only [PCMWireFields.physicalFields,encodeWire,shadowConfig,List.map_cons,List.map_nil,List.cons_append,List.nil_append,List.getElem_cons_succ,List.getElem_cons_zero]
    change ((outCells T c.output).map (beBits 2)).flatten=flatTrit (outCells T c.output)
    induction (outCells T c.output) with
    | nil=>rfl
    | cons a L ih=>simp [flatTrit] at ih ⊢; rw [ih]
  have hp:readPos w=U c.output.length:=by simp [readPos,hhead,oneHot_findIdx (by omega : c.output.length<T+1)]
  have hlen:(outCells T c.output).length=T+1:=by simp [outCells];omega
  have hg:∀ i<(outCells T c.output).length,(outCells T c.output).getD i 0<3:=by
    intro i hi
    have hm:=getD_mem (d:=0) hi
    unfold outCells at hm ⊢
    rw [List.mem_append] at hm
    rcases hm with hm|hm
    · obtain ⟨b,_,hb⟩:=List.mem_map.mp hm
      rw [←hb]
      cases b <;> decide
    · have ht:=List.eq_of_mem_replicate hm
      rw [ht]
      decide
  have hout:readOutput w=c.output:=by
    rw [readOutput_exact _ _ _ hp hcell (by omega) hg]
    exact extract_shadow T c
  have hs:nth 0 w=oneHot (C.q+2) c.state:=by
    rw [hrow,nth_encode _ _ (by simp [PCMWireFields.physicalFields])]
    simp [PCMWireFields.physicalFields,encodeWire,shadowConfig,shadowCode]
    try rfl
  have hstatePos:statePos w=U c.state:=by simp [statePos,hs,oneHot_findIdx hstate]
  exact ⟨hstatePos,hout⟩

theorem runOutput_of_fields (f:Word→Word)(w:Word)(q:Nat)(c:Config)
    (hs:statePos (finalRow f w)=U c.state)
    (hq:PCMCodeShape.qWord (nth 0 (rowShadowQuery w))=U q)
    (ho:readOutput (finalRow f w)=c.output):
    runOutput f w=if c.state==q then c.output else [] :=by
  have ht:acceptFlag f w=(c.state==q):=by
    apply Bool.eq_iff_iff.mpr
    unfold acceptFlag
    rw [eqW_exact]
    change statePos (finalRow f w)=PCMCodeShape.qWord (nth 0 (rowShadowQuery w)) ↔ _
    rw [hs,hq,beq_iff_eq]
    constructor
    · intro h
      have he:=congrArg List.length h
      simpa [U] using he
    · intro h;rw [h]
  rw [runOutput,ht,ho]

theorem exact_shadow_q (C:Code)(F:Word)(T:Nat)(hC:Legal .search C):
    PCMCodeShape.qWord (nth 0 (rowShadowQuery (input C F T)))=U C.q:=by
  rw [rowShadowQuery_exact _ _ _ hC]
  have hc:=qField_exact (shadowCode C) F T (shadowCode_legal _ hC)
  unfold qField at hc
  rw [show nth 0 (query (shadowCode C) F T T)=markedCode .decision (shadowCode C) from nth_encode _ _ (by simp)]
  rw [show nth 0 (DynamicTraceAssembly.input (shadowCode C) F T)=markedCode .decision (shadowCode C) from nth_encode _ _ (by simp)] at hc
  exact hc

theorem actual_shadow_read (C:Code)(F:Word)(T:Nat)(hC:Legal .search C)
    (f:Word→Word)(hf:ActualRowAt f):
    let c:=iterate (step .search (some C) F) (initial .search (some C) T) T
    runOutput f (input C F T)=if c.state==C.q then c.output else [] :=by
  dsimp only
  let c:=iterate (step .search (some C) F) (initial .search (some C) T) T
  let w:=finalRow f (input C F T)
  have hrow:=row_shadow_exact C F T hC f hf
  change w=encode (PCMWireFields.physicalFields (encodeWire .decision (shadowCode C).q F.length T (shadowConfig T c))) at hrow
  have ho:c.output.length≤T:=search_output_bound C F T T
  have hstate:c.state<C.q+2:=by
    have hi:=iterate_inv .search C F T T (serialize_exact .search C hC)
    have hle:c.state≤C.q+1:=hi.1
    omega
  obtain ⟨hstatePos,hout⟩:=shadow_field_extract C F T c w ho hstate hrow
  exact runOutput_of_fields f (input C F T) C.q c hstatePos (exact_shadow_q C F T hC) hout

theorem paid_search_native :
    ∃ f:Word→Word,WRep f ∧ ∀ C F T,Legal .search C→
      let c:=iterate (step .search (some C) F) (initial .search (some C) T) T
      f (input C F T)=if c.state==C.q then c.output else [] :=by
  obtain ⟨f,hf,he⟩:=DynamicConfigIndexFull.actualRowAt_native
  exact ⟨runOutput f,runOutput_rep _ hf,fun C F T hc=>actual_shadow_read C F T hc f he⟩
#print axioms paid_search_native
end
end ATG.PaperII.NativeShadowRead2466
