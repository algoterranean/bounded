import PaperIIPCMCodeTable
import PaperIIPCMCheckerWord
import PaperIIPCMTraceDims
/-! Actual field projections and normalization of the physical trace
certificate input. Time normalization is only unary length, matching the
native trace clock; it does not certify any time/degree fields. -/
set_option maxHeartbeats 350000
namespace ATG.PaperII.PCMRowsInput
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose ConePack
open PCMTraceDims PCMCodeShape

def input (E F:Word) (c:PCMNativeCert.Cert):Word:=encode [E,F,PCMCheckerWord.encodeCert c]
def codeField:Word→Word:=nth 0
def formulaField:Word→Word:=nth 1
def rawField (w:Word):Word:=strip (formulaField w)
def certField:Word→Word:=nth 2
def timeField (w:Word):Word:=nth 0 (certField w)
def timeUnary:Word→Word:=unaryOf timeField
def traceField (w:Word):Word:=nth 2 (certField w)
def qField (w:Word):Word:=qWord (codeField w)
def dataOf:Word→Word:=packFields [qField,rawField,timeUnary,traceField,fun _=>[]]
def rawDataOf:Word→Word:=packFields [qField,rawField,timeField,traceField,fun _=>[]]

theorem codeField_rep:WRep codeField:=nth_rep 0
theorem rawField_rep:WRep rawField:=PCMWordCompFull.wordComp strip formulaField PCMStrip.strip_rep (nth_rep 1)
theorem timeField_rep:WRep timeField:=compose_nth_rep 0 2
theorem timeUnary_rep:WRep timeUnary:=unaryOf_rep timeField timeField_rep
theorem traceField_rep:WRep traceField:=compose_nth_rep 2 2
theorem qField_rep:WRep qField:=PCMWordCompFull.wordComp qWord codeField qWord_rep codeField_rep
theorem dataOf_rep:WRep dataOf:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact qField_rep
  · exact rawField_rep
  · exact timeUnary_rep
  · exact traceField_rep
  · exact ProducerBasic.const_rep []
theorem rawDataOf_rep:WRep rawDataOf:=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact qField_rep
  · exact rawField_rep
  · exact timeField_rep
  · exact traceField_rep
  · exact ProducerBasic.const_rep []

theorem fields_exact (k:Kind) (E F:Word) (c:PCMNativeCert.Cert) (C:Code) (raw:Word)
    (he:parseMarked k E=some C) (hf:unmark F=some raw):
    let w:=input E F c
    codeField w=E ∧ rawField w=raw ∧ timeField w=c.time ∧
      timeUnary w=List.replicate (PCMNativeCert.tau c) true ∧ traceField w=c.trace ∧
      qField w=List.replicate C.q true :=by
  intro w
  have h0:codeField w=E:=nth_encode _ _ (by simp)
  have h1:formulaField w=F:=nth_encode _ _ (by simp)
  have h2:certField w=PCMCheckerWord.encodeCert c:=nth_encode _ _ (by simp)
  have hr:rawField w=raw:=by unfold rawField;rw [h1];simp [strip,hf]
  have ht:timeField w=c.time:=by unfold timeField;rw [h2];exact nth_encode _ _ (by simp [PCMCheckerWord.encodeCert])
  have hz:traceField w=c.trace:=by unfold traceField;rw [h2];exact nth_encode _ _ (by simp [PCMCheckerWord.encodeCert])
  obtain ⟨D,hE,hq,hD,_,_⟩:=parseMarked_exact he
  have hsc:0<scans k:=by cases k <;> decide
  have hrw:0<rowWidth k C.q:=by unfold rowWidth width;omega
  have hCap:C.q≤D.length:=by
    rw [hD];exact (Nat.le_mul_of_pos_right _ hsc).trans (Nat.le_mul_of_pos_right _ hrw)
  have hE':E=mark (List.replicate C.q true++[false]++D):=by simpa [List.append_assoc] using hE
  have hQ:qField w=List.replicate C.q true:=by unfold qField;rw [h0,hE'];exact qWord_literal _ _ hCap
  refine ⟨h0,hr,ht,?_,hz,hQ⟩
  simp [timeUnary,unaryOf,ht,PCMNativeCert.tau]

theorem dataOf_exact (k:Kind) (E F:Word) (c:PCMNativeCert.Cert) (C:Code) (raw:Word)
    (he:parseMarked k E=some C) (hf:unmark F=some raw):
    dataOf (input E F c)=data C.q raw (PCMNativeCert.tau c) c.trace 0:=by
  obtain ⟨h0,hr,ht,hu,hz,hq⟩:=fields_exact k E F c C raw he hf
  unfold dataOf packFields data
  simp only [List.map_cons,List.map_nil,List.replicate_zero,hq,hr,hu,hz]

theorem rawDataOf_exact (k:Kind) (E F:Word) (c:PCMNativeCert.Cert) (C:Code) (raw:Word)
    (he:parseMarked k E=some C) (hf:unmark F=some raw)
    (hu:c.time=List.replicate (PCMNativeCert.tau c) true):
    rawDataOf (input E F c)=data C.q raw (PCMNativeCert.tau c) c.trace 0:=by
  obtain ⟨h0,hr,ht,_,hz,hq⟩:=fields_exact k E F c C raw he hf
  unfold rawDataOf packFields data
  simp only [List.map_cons,List.map_nil,List.replicate_zero,hq,hr,ht,hz,hu]
#print axioms codeField_rep
#print axioms rawField_rep
#print axioms timeField_rep
#print axioms timeUnary_rep
#print axioms traceField_rep
#print axioms qField_rep
#print axioms dataOf_rep
#print axioms rawDataOf_rep
#print axioms fields_exact
#print axioms dataOf_exact
#print axioms rawDataOf_exact
end ATG.PaperII.PCMRowsInput
