import PaperIIControllerRelocateRow
import PaperIIControllerSearchBuffer
import PaperIIPCMSearchWrapper
set_option maxHeartbeats 500000
namespace ATG.PaperII.ControllerSearchWrapLive1067
open PaperI.Native Loader PCMKernelClosure PCMRecordFields PCMRecordCompose PCMWordCompFull
open ControllerStripNative (flattenFields flattenFields_rep flattenFields_exact value value_rep)
open ControllerRelocateRow
open CanonicalClockNative (U)
open ConePack

/-- Input directly uses existing row-relocation context: old q, new q+15,
zero offset, original two terminal destinations, exact old decision row.
No live source computation or interpretation. -/
def input (P:PCMDecisionTwin.Spec)(s a w v:Nat):Word:=
  ControllerRelocateRow.input P.q (P.q+15) 0 P.q (P.q+1) (PCMDecisionTwin.row P s a w v)

def actionField (i:Nat)(w:Word):Word:=nth (i+1) (nth 5 w)
theorem actionField_rep (i:Nat):WRep (actionField i):=compose_nth_rep _ _
def rowNative:Word→Word:=flattenFields
  [targetBits,actionField 0,actionField 1,actionField 5,actionField 6,actionField 7,value 0]
theorem rowNative_rep:WRep rowNative:=by
  apply flattenFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact targetBits_rep
  · exact actionField_rep _
  · exact actionField_rep _
  · exact actionField_rep _
  · exact actionField_rep _
  · exact actionField_rep _
  · exact value_rep _

theorem target_live (P:PCMDecisionTwin.Spec)(s a w v:Nat)
    (hs:s<P.q)(ha:a<4)(hw:w<3)(hv:v<3):
    targetBits (input P s a w v)=beBits (width (P.q+15)) (P.action s a w v).dest:=by
  let r:=PCMDecisionTwin.row P s a w v
  have hr:r.dest≤P.q+1:=(P.legal s a w v hs ha hw hv).1
  have hd:mappedDest P.q 0 P.q (P.q+1) r.dest=r.dest:=by
    unfold mappedDest
    by_cases h:r.dest=P.q <;> by_cases h':r.dest=P.q+1 <;> simp_all
  unfold input targetBits
  rw [target_exact _ _ _ _ _ _ hr,hd]
  have wl:=width_exact P.q (P.q+15) 0 P.q (P.q+1) r
  have hb:(U r.dest).length<2^(totalWidth (ControllerRelocateRow.input P.q (P.q+15) 0 P.q (P.q+1) r)).length:=by
    rw [wl]
    simp only [U,List.length_replicate]
    exact (show r.dest≤P.q+15+1 by omega).trans_lt (width_bound _)
  rw [PCMRankWord.padded_beBits _ _ hb,wl]
  simp [U,r,PCMDecisionTwin.row]

theorem field_exact (P:PCMDecisionTwin.Spec)(s a w v i:Nat)(hi:i<11):
    actionField i (input P s a w v)=beBits 2 ((PCMDecisionTwin.row P s a w v).actions.getD i 0):=by
  unfold actionField input
  rw [show nth 5 (ControllerRelocateRow.input P.q (P.q+15) 0 P.q (P.q+1) (PCMDecisionTwin.row P s a w v))=
    PCMRecordCanonical.codeRecord P.q (PCMDecisionTwin.row P s a w v) from nth_encode _ _ (by simp)]
  exact PCMRecordCanonical.action_nth _ _ _ (by simpa [PCMDecisionTwin.row] using hi)

theorem row_exact (P:PCMDecisionTwin.Spec)(M:Bool)(s a w v:Nat)
    (hs:s<P.q)(ha:a<4)(hw:w<3)(hv:v<3):
    rowNative (input P s a w v)=rowBits .search (PCMSearchWrapper.q P)
      (PCMSearchTwin.row (PCMSearchWrapper.spec P M) s a w v):=by
  rw [rowNative,flattenFields_exact]
  simp only [List.map_cons,List.map_nil,target_live _ _ _ _ _ hs ha hw hv,
    field_exact _ _ _ _ _ 0 (by decide),field_exact _ _ _ _ _ 1 (by decide),
    field_exact _ _ _ _ _ 5 (by decide),field_exact _ _ _ _ _ 6 (by decide),
    field_exact _ _ _ _ _ 7 (by decide),value]
  simp [rowBits,PCMDecisionTwin.row,PCMSearchTwin.row,PCMSearchWrapper.spec,PCMSearchWrapper.action,PCMSearchWrapper.q,
    hs,blocks,List.getD_eq_getElem?_getD,List.append_assoc]

#print axioms row_exact
#print axioms rowNative_rep
end ATG.PaperII.ControllerSearchWrapLive1067
