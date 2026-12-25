import PaperIIPCMWireFieldsExact
import PaperIIPCMRecordWireEnvelope
import PaperIIPCMInitialWire
import PaperIIPCMPermitTableFull
set_option maxHeartbeats 700000
namespace ATG.PaperII.PCMGlobalTrace
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack PCMRecordCompose
open PCMRecordHeadStep PCMTraceDims PCMWireFields PCMPermitTableAlgebra
open PCMRecordWireEnvelope PCMInitialWire

/-- Context contains the original packed trace, plus the rank/code lists
which the outer validated-code/rank parser constructs. No supplied decoded
execution rows or selected transition identifiers. -/
def ctx (q:Nat) (F:Word) (T:Nat) (trace ranks table:Word):Word:=
  encode [List.replicate q true,F,List.replicate T true,trace,ranks,table]

def contextField (j:Nat) (w:Word):Word:=nth j (right w)
theorem contextField_rep (j:Nat):WRep (contextField j):=
  PCMWordCompFull.wordComp (nth j) right (nth_rep j) PCMRight.right_rep

def indexNext (w:Word):Word:=left w++[true]
theorem indexNext_rep:WRep indexNext:=
  ProducerClockFields.append_rep left (fun _=>[true]) PCMLeft.left_rep (ProducerBasic.const_rep _)

def withIndex (f:Word→Word):Word→Word:=
  packFields [contextField 0,contextField 1,contextField 2,contextField 3,f]
theorem withIndex_rep (f:Word→Word) (hf:WRep f):WRep (withIndex f):=by
  apply packFields_rep
  intro g hg
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl
  · exact contextField_rep _
  · exact contextField_rep _
  · exact contextField_rep _
  · exact contextField_rep _
  · exact hf

def wireAt (k:Kind) (f:Word→Word):Word→Word:=fun w=>wireRecord k (withIndex f w)
theorem wireAt_rep (k:Kind) (f:Word→Word) (hf:WRep f):WRep (wireAt k f):=
  PCMWordCompFull.wordComp (wireRecord k) (withIndex f) (wireRecord_rep k) (withIndex_rep f hf)

def shapeInput (k:Kind):Word→Word:=packFields [contextField 0,unaryOf (contextField 1),contextField 2,wireAt k left]
theorem shapeInput_rep (k:Kind):WRep (shapeInput k):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl
  · exact contextField_rep _
  · exact unaryOf_rep _ (contextField_rep _)
  · exact contextField_rep _
  · exact wireAt_rep _ _ PCMLeft.left_rep

def stepInput (k:Kind):Word→Word:=
  packFields [contextField 1,contextField 4,contextField 5,wireAt k left,wireAt k indexNext,contextField 2]
theorem stepInput_rep (k:Kind):WRep (stepInput k):=by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl|rfl
  · exact contextField_rep _
  · exact contextField_rep _
  · exact contextField_rep _
  · exact wireAt_rep _ _ PCMLeft.left_rep
  · exact wireAt_rep _ _ indexNext_rep
  · exact contextField_rep _

def zeroInput (w:Word):Word:=withIndex left (pairRaw [] w)
theorem zeroInput_rep:WRep zeroInput :=
  PCMWordCompFull.wordComp (withIndex left) (fun w=>pairRaw [] w)
    (withIndex_rep _ PCMLeft.left_rep) (PCMPairFull.pair _ _ (ProducerBasic.const_rep []) PCMIdentity.identity_rep)

def beforeBound (w:Word):Word:=predWord (nth 2 w)
theorem beforeBound_rep:WRep beforeBound:=
  PCMWordCompFull.wordComp predWord (nth 2) predWord_rep (nth_rep 2)

def checkAllShape (k:Kind) (shape:Word→Bool):Word→Bool:=
  allOf (fun w=>shape (shapeInput k w)) (nth 2) id
theorem checkAllShape_rep (k:Kind) (shape:Word→Bool) (hs:BRep shape):BRep (checkAllShape k shape):=
  allOf_rep PCMPermitTableFull.table _ _ _
    (PCMBooleanComp.boolComp shape (shapeInput k) hs (shapeInput_rep k)) (nth_rep 2) PCMIdentity.identity_rep

def checkAllSteps (k:Kind) (w:Word):Bool:=
  (nth 2 w==[]) || allOf (fun w=>wireStepCheck k (stepInput k w)) beforeBound id w
theorem checkAllSteps_rep (k:Kind):BRep (checkAllSteps k):=
  PCMBooleanClosure.disjunction _ _
    (PCMBooleanComp.boolComp (eqConst []) (nth 2) (eqConst_rep []) (nth_rep 2))
    (allOf_rep PCMPermitTableFull.table _ _ _
      (PCMBooleanComp.boolComp (wireStepCheck k) (stepInput k) (wireStepCheck_rep k) (stepInput_rep k))
      beforeBound_rep PCMIdentity.identity_rep)

def traceCheck (k:Kind) (shape:Word→Bool) (w:Word):Bool:=
  traceShape k (zeroInput w) && initialCheck k (zeroInput w) &&
  checkAllShape k shape w && checkAllSteps k w

theorem traceCheck_rep (k:Kind) (shape:Word→Bool) (hs:BRep shape):BRep (traceCheck k shape):=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _
        (PCMBooleanComp.boolComp (traceShape k) zeroInput (traceShape_rep k) zeroInput_rep)
        (PCMBooleanComp.boolComp (initialCheck k) zeroInput (initialCheck_rep k) zeroInput_rep))
      (checkAllShape_rep k shape hs))
    (checkAllSteps_rep k)

#print axioms withIndex_rep
#print axioms wireAt_rep
#print axioms shapeInput_rep
#print axioms stepInput_rep
#print axioms zeroInput_rep
#print axioms checkAllShape_rep
#print axioms checkAllSteps_rep
#print axioms traceCheck_rep
end ATG.PaperII.PCMGlobalTrace
