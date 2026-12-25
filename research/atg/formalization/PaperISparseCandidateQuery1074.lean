import PaperISparseCandidateFields1074
import PaperISparseAccept1073

namespace PaperI.SparseCandidateQuery1074
open PaperI.Native SparseEnumeration1072 SparseCandidateFields1074
open ATG.PaperII PCMKernelClosure PCMWordCompFull PCMRecordFields
open ControllerWordOps PCMRecordCompose
open CanonicalClockNative (U)
open ConePack
noncomputable section
set_option maxHeartbeats 200000

def markedField : WF:=fun w=>mark (codeField w)
theorem markedField_rep:WRep markedField:=wordComp mark codeField PCMMarker.marker_rep codeField_rep
def clockField (s:Nat):WF:=times coeffField (fun w=>U ((w.length+2)^s))
theorem clockField_rep (s:Nat):WRep (clockField s):=times_rep coeffField (fun w=>U ((w.length+2)^s)) coeffField_rep (ProducerPower.power_rep s)
def query (s:Nat):WF:=packFields [markedField,id,clockField s]
theorem query_rep (s:Nat):WRep (query s):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact markedField_rep
  · exact PCMIdentity.identity_rep
  · exact clockField_rep _

theorem query_exact (s:Nat)(F:Word)(hd:distinguished F=true):
    query s F=SparseAccept1073.input (SparseEnumeration1072.candidate (sparseIndex F)).1 F
      ((SparseEnumeration1072.candidate (sparseIndex F)).2*(F.length+2)^s):=by
  obtain ⟨j,hj,hF⟩:=(distinguished_iff F).mp hd
  have hj':0<sparseIndex F:=by rw [hF,(sparse_index j).2];exact hj
  have hn:0<F.length:=by rw [hF,(sparse_index j).1];exact Nat.two_pow_pos _
  obtain ⟨he,hc⟩:=fields_exact F hn hj'
  unfold query packFields markedField clockField
  simp only [List.map_cons,List.map_nil,he,id_eq,times_U,hc,U,List.length_replicate]
  rfl

#print axioms query_rep
#print axioms query_exact
end
end PaperI.SparseCandidateQuery1074
