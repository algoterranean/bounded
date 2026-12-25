import PaperIIPCMDescriptor
import PaperIIPCMLiteralLearner
set_option maxHeartbeats 2000000
namespace ATG.PaperII.PCMEventInputs
open PaperI.Native PCMKernelClosure PCMRecordFields PCMEnum ConePack PCMRecordCompose PCMDescriptor

/-- Input is the encoded conflict record. Actual dynamic descriptor
enumeration is used, never evaluation of the represented machine. -/
def specField (w:Word):Word:=specOf (nth 0 w)
def routineField (w:Word):Word:=routineOf (nth 1 w)
def sRoutine (w:Word):Word:=nth 0 (specField w)
def qRoutine (w:Word):Word:=nth 1 (specField w)
def numericField (w:Word):Word:=nth 2 (specField w)
def mRaw (w:Word):Word:=List.replicate (nth 2 w).length true
def jRaw (w:Word):Word:=List.replicate (nth 1 w).length true
def mMarked (w:Word):Word:=mark (mRaw w)
def jMarked (w:Word):Word:=mark (jRaw w)
def queryInner (w:Word):Word:=mark (pairRaw (nth 3 w) (nth 4 w))
def queryMarked (w:Word):Word:=mark (pairRaw (mRaw w) (queryInner w))

theorem specField_rep:WRep specField :=
  PCMWordCompFull.wordComp specOf (nth 0) specOf_rep (nth_rep 0)
theorem routineField_rep:WRep routineField :=
  PCMWordCompFull.wordComp routineOf (nth 1) routineOf_rep (nth_rep 1)
theorem sRoutine_rep:WRep sRoutine :=
  PCMWordCompFull.wordComp (nth 0) specField (nth_rep 0) specField_rep
theorem qRoutine_rep:WRep qRoutine :=
  PCMWordCompFull.wordComp (nth 1) specField (nth_rep 1) specField_rep
theorem numericField_rep:WRep numericField :=
  PCMWordCompFull.wordComp (nth 2) specField (nth_rep 2) specField_rep
theorem mRaw_rep:WRep mRaw :=
  PCMWordCompFull.wordComp (fun w=>List.replicate w.length true) (nth 2) ProducerBasic.unary_rep (nth_rep 2)
theorem jRaw_rep:WRep jRaw :=
  PCMWordCompFull.wordComp (fun w=>List.replicate w.length true) (nth 1) ProducerBasic.unary_rep (nth_rep 1)
theorem mMarked_rep:WRep mMarked :=
  PCMWordCompFull.wordComp mark mRaw PCMMarker.marker_rep mRaw_rep
theorem jMarked_rep:WRep jMarked :=
  PCMWordCompFull.wordComp mark jRaw PCMMarker.marker_rep jRaw_rep
theorem queryInner_rep:WRep queryInner :=
  PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep (PCMPairFull.pair _ _ (nth_rep 3) (nth_rep 4))
theorem queryMarked_rep:WRep queryMarked :=
  PCMWordCompFull.wordComp mark _ PCMMarker.marker_rep (PCMPairFull.pair _ _ mRaw_rep queryInner_rep)

def sInput:Word→Word:=packFields [sRoutine,mMarked,nth 5]
def qInput:Word→Word:=packFields [qRoutine,queryMarked,nth 6]
def hInput:Word→Word:=packFields [routineField,mMarked,nth 7]

theorem sInput_rep:WRep sInput := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact sRoutine_rep
  · exact mMarked_rep
  · exact nth_rep _
theorem qInput_rep:WRep qInput := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact qRoutine_rep
  · exact queryMarked_rep
  · exact nth_rep _
theorem hInput_rep:WRep hInput := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact routineField_rep
  · exact mMarked_rep
  · exact nth_rep _

theorem conflict_extract (c:PCMLiteralLearner.ConflictData):
    let w:=PCMLiteralLearner.encodeConflict c
    sInput w=encode [encodeRoutine (specAt c.r.length).1,PCMBatch.unaryInput c.m.length,PCMCheckerWord.encodeCert c.sCert] ∧
    qInput w=encode [encodeRoutine (specAt c.r.length).2.1,PCMChecker.queryInput c.m.length c.F c.base,PCMCheckerWord.encodeCert c.qCert] ∧
    hInput w=encode [encodeRoutine (routineAt c.j.length),PCMBatch.unaryInput c.m.length,PCMCheckerWord.encodeCert c.hCert] ∧
    numericField w=(specAt c.r.length).2.2 ∧ jMarked w=PCMBatch.unaryInput c.j.length := by
  dsimp only
  let w:=PCMLiteralLearner.encodeConflict c
  have h0:nth 0 w=c.r:=nth_encode _ _ (by simp)
  have h1:nth 1 w=c.j:=nth_encode _ _ (by simp)
  have h2:nth 2 w=c.m:=nth_encode _ _ (by simp)
  have h3:nth 3 w=c.F:=nth_encode _ _ (by simp)
  have h4:nth 4 w=c.base:=nth_encode _ _ (by simp)
  have h5:nth 5 w=PCMCheckerWord.encodeCert c.sCert:=nth_encode _ _ (by simp)
  have h6:nth 6 w=PCMCheckerWord.encodeCert c.qCert:=nth_encode _ _ (by simp)
  have h7:nth 7 w=PCMCheckerWord.encodeCert c.hCert:=nth_encode _ _ (by simp)
  have hs:specField w=encode [encodeRoutine (specAt c.r.length).1,encodeRoutine (specAt c.r.length).2.1,(specAt c.r.length).2.2]:=by simp [specField,h0,specOf_exact]
  have hh:routineField w=encodeRoutine (routineAt c.j.length):=by simp [routineField,h1,routineOf_exact]
  have hS:sRoutine w=encodeRoutine (specAt c.r.length).1:=by
    rw [sRoutine,hs];exact nth_encode _ _ (by simp)
  have hQ:qRoutine w=encodeRoutine (specAt c.r.length).2.1:=by
    rw [qRoutine,hs];exact nth_encode _ _ (by simp)
  have hN:numericField w=(specAt c.r.length).2.2:=by
    rw [numericField,hs];exact nth_encode _ _ (by simp)
  change sInput w=_ ∧ qInput w=_ ∧ hInput w=_ ∧ numericField w=_ ∧ jMarked w=_
  simp [sInput,qInput,hInput,packFields,hS,hQ,hh,hN,h5,h6,h7,mMarked,jMarked,mRaw,jRaw,h1,h2,queryMarked,queryInner,h3,h4,PCMBatch.unaryInput,PCMChecker.queryInput,mark_pairRaw]

/-- The numeric certificate is drawn from the second actual event
field, while code and unary j are selected from the first. -/
def numericInput (w:Word):Word:=packFields [fun w=>numericField (nth 0 w),fun w=>jMarked (nth 0 w),nth 1] w
theorem numericInput_rep:WRep numericInput := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact PCMWordCompFull.wordComp numericField (nth 0) numericField_rep (nth_rep 0)
  · exact PCMWordCompFull.wordComp jMarked (nth 0) jMarked_rep (nth_rep 0)
  · exact nth_rep _

theorem numeric_extract (c:PCMLiteralLearner.ConflictData) (t:PCMNativeCert.Cert):
    numericInput (encode [PCMLiteralLearner.encodeConflict c,PCMCheckerWord.encodeCert t])=
      encode [PCMNumericTrace.numericCode c.r.length,PCMBatch.unaryInput c.j.length,PCMCheckerWord.encodeCert t] := by
  let w:=encode [PCMLiteralLearner.encodeConflict c,PCMCheckerWord.encodeCert t]
  have h0:nth 0 w=PCMLiteralLearner.encodeConflict c:=nth_encode _ _ (by simp)
  have h1:nth 1 w=PCMCheckerWord.encodeCert t:=nth_encode _ _ (by simp)
  have h:=conflict_extract c
  change numericInput w=_
  simp [numericInput,packFields,h0,h1,PCMNumericTrace.numericCode,h.2.2.2.1,h.2.2.2.2]

#print axioms specField_rep
#print axioms routineField_rep
#print axioms sRoutine_rep
#print axioms qRoutine_rep
#print axioms numericField_rep
#print axioms mRaw_rep
#print axioms jRaw_rep
#print axioms mMarked_rep
#print axioms jMarked_rep
#print axioms queryInner_rep
#print axioms queryMarked_rep
#print axioms sInput_rep
#print axioms qInput_rep
#print axioms hInput_rep
#print axioms conflict_extract
#print axioms numericInput_rep
#print axioms numeric_extract
end ATG.PaperII.PCMEventInputs
