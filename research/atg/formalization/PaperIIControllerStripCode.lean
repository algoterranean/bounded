import PaperIIControllerStripEmit
set_option maxHeartbeats 600000
namespace ATG.PaperII.ControllerStripNative
open PaperI.Native PCMKernelClosure PCMRecordCompose PCMWordCompFull
open ControllerWordOps PCMPermitTableAlgebra
open CanonicalClockNative (U)
open ConePack Loader SourceOutputTransform SourceMarkerClosure
noncomputable section

def rowBound:WF:=dec (times newCount (num 36))
theorem rowBound_rep:WRep rowBound:=dec_rep _ (times_rep _ _ newCount_rep (num_rep 36))
def body:WF:=fun w=>PCMFlattenFull.flatten (tableOf emitRow rowBound id w)
theorem body_rep:WRep body:=wordComp PCMFlattenFull.flatten (tableOf emitRow rowBound id)
  PCMFlattenFull.flatten_rep (tableOf_rep PCMPermitTableFull.table _ _ _ emitRow_rep rowBound_rep PCMIdentity.identity_rep)
def header:WF:=fun w=>newCount w++[false]
theorem header_rep:WRep header:=ProducerClockFields.append_rep newCount (fun _=>[false]) newCount_rep (ProducerBasic.const_rep _)
def serialize:WF:=fun w=>mark (header w++body w)
theorem serialize_rep:WRep serialize:=wordComp mark (fun w=>header w++body w) PCMMarker.marker_rep
  (ProducerClockFields.append_rep header body header_rep body_rep)

theorem rowBound_exact (C:Code)(hc:Legal .search C):
    (rowBound (markedCode .search C)).length+1=SourceOutputTransform.q stripFilter C*36:=by
  have hN:newCount (markedCode .search C)=U ((C.q+1)*3):=newCount_exact C hc
  rw [rowBound,dec,times_U,hN,show num 36 (markedCode .search C)=U 36 from rfl]
  simp only [U,List.length_replicate,PCMRecordHeadStep.predWord_unary]
  change _=(C.q+1)*3*36
  omega

theorem body_exact (C:Code)(hc:Legal .search C):
    body (markedCode .search C)=bodyBits .search (SourceOutputTransform.q stripFilter C)
      (code stripFilter C).rows:=by
  unfold body
  rw [tableOf_exact,rowBound_exact _ hc,PCMFlattenFull.flatten_encoded]
  unfold code bodyBits blocks
  simp only [List.map_map,id_eq,Function.comp_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro j hj
  exact emitRow_exact C j hc

/-- Exact actual variable-code stripRoutine table serializer. The
new table consists of the real three-state output filter product,
with the actual original row actions and genuine final flush rows. -/
theorem serialize_exact (C:Code)(hc:Legal .search C):
    serialize (markedCode .search C)=markedCode .search (code stripFilter C):=by
  rw [serialize,header,newCount_exact _ hc,body_exact _ hc]
  unfold markedCode code SourceOutputTransform.q
  simp [U,stripFilter,List.append_assoc]

theorem stripRoutine_code (P:SourceModel.Routine):
    serialize (markedCode .search P.code)=markedCode .search (stripRoutine P).code:=
  serialize_exact P.code P.legal

#print axioms serialize_rep
#print axioms rowBound_exact
#print axioms body_exact
#print axioms serialize_exact
#print axioms stripRoutine_code
end
end ATG.PaperII.ControllerStripNative
