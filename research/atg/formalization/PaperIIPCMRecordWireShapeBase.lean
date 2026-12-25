import PaperIIPCMRecordTritStream
import PaperIIPCMRecordOutputShape
import PaperIIPCMRecordCompose
set_option maxHeartbeats 500000
set_option maxRecDepth 3000
namespace ATG.PaperII.PCMRecordWireShape
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal PCMRecordHot
open PCMRecordCodeRow PCMRecordHeadStep PCMRecordTapeStep PCMRecordCompose PCMRecordTritStream PCMRecordOutputShape ConePack

/-- Exact field convention: state, input head, K work heads, K flattened
two-bit work arrays, output length, output bits. These are the fields of
the original flat wireCodec in their original order. -/
def wireFields (w:WireRow):List Word :=
  [w.state,w.inputHead]++w.workHeads++w.workCells.map List.flatten++[w.outLength,w.outBits]
def wireRecord (w:WireRow):Word:=encode (wireFields w)
def rowInput (q n T:Nat) (w:Word):Word:=
  encode [List.replicate q true,List.replicate n true,List.replicate T true,w]

def inField (j:Nat) (w:Word):Word:=nth j (nth 3 w)
def qWidth (w:Word):Word:=nth 0 w++[true,true]
def nWidth (w:Word):Word:=nth 1 w++[true,true]
def tWidth (w:Word):Word:=nth 2 w++[true]
def cellsWidth (w:Word):Word:=tWidth w++tWidth w

theorem inField_rep (j:Nat):WRep (inField j):=compose_nth_rep j 3
theorem qWidth_rep : WRep qWidth:=ProducerClockFields.append_rep _ _ (nth_rep 0) (ProducerBasic.const_rep _)
theorem nWidth_rep : WRep nWidth:=ProducerClockFields.append_rep _ _ (nth_rep 1) (ProducerBasic.const_rep _)
theorem tWidth_rep : WRep tWidth:=ProducerClockFields.append_rep _ _ (nth_rep 2) (ProducerBasic.const_rep _)
theorem cellsWidth_rep : WRep cellsWidth:=ProducerClockFields.append_rep _ _ tWidth_rep tWidth_rep

def typedHot (f:Word→Word) (j:Nat) (w:Word):Bool:=hotField (pairRaw (f w) (inField j w))

theorem typedHot_rep (f:Word→Word) (j:Nat) (hf:WRep f):BRep (typedHot f j):=
  PCMBooleanComp.boolComp hotField _ hotField_rep (PCMPairFull.pair _ _ hf (inField_rep j))

def tapeShape (k:Kind) (i:Nat) (w:Word):Bool:=
  typedHot tWidth (2+i) w &&
  lengthW cellsWidth (inField (2+tapes k+i)) w &&
  tritsOK (inField (2+tapes k+i) w)

theorem tapeShape_rep (k:Kind) (i:Nat):BRep (tapeShape k i):=
  PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _ (typedHot_rep _ _ tWidth_rep)
      (lengthW_rep _ _ cellsWidth_rep (inField_rep _)))
    (PCMBooleanComp.boolComp tritsOK _ tritsOK_rep (inField_rep _))

def wireOutputRecord (k:Kind):Word→Word:=packFields [inField (2+2*tapes k),inField (3+2*tapes k)]

theorem wireOutputRecord_rep (k:Kind):WRep (wireOutputRecord k) := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact inField_rep _
  · exact inField_rep _

def wireOutputInput (k:Kind) (w:Word):Word:=pairRaw (tWidth w) (wireOutputRecord k w)

theorem wireOutputInput_rep (k:Kind):WRep (wireOutputInput k):=
  PCMPairFull.pair _ _ tWidth_rep (wireOutputRecord_rep k)

def searchOutputShape (k:Kind) (w:Word):Bool:=outputShape (wireOutputInput k w)
def decisionOutputShape (k:Kind) (w:Word):Bool:=
  eqConst [] (inField (2+2*tapes k) w) && eqConst [] (inField (3+2*tapes k) w)

theorem searchOutputShape_rep (k:Kind):BRep (searchOutputShape k):=
  PCMBooleanComp.boolComp outputShape (wireOutputInput k) outputShape_rep (wireOutputInput_rep k)

theorem decisionOutputShape_rep (k:Kind):BRep (decisionOutputShape k):=
  PCMConjunctionFull.conjunction (fun w=>eqConst [] (inField (2+2*tapes k) w))
    (fun w=>eqConst [] (inField (3+2*tapes k) w))
    (PCMBooleanComp.boolComp (eqConst []) (inField (2+2*tapes k)) (eqConst_rep []) (inField_rep _))
    (PCMBooleanComp.boolComp (eqConst []) (inField (3+2*tapes k)) (eqConst_rep []) (inField_rep _))

def rowOutputShape : Kind→Word→Bool
  | .search=>searchOutputShape .search
  | .decision=>decisionOutputShape .decision

theorem rowOutputShape_rep (k:Kind):BRep (rowOutputShape k) := by
  cases k
  · exact searchOutputShape_rep .search
  · exact decisionOutputShape_rep .decision

def rowShapeCheck (k:Kind) (w:Word):Bool:=
  arity 4 w && arity (4+2*tapes k) (nth 3 w) &&
  typedHot qWidth 0 w && typedHot nWidth 1 w &&
  allChecks ((List.range (tapes k)).map (tapeShape k)) w &&
  rowOutputShape k w

theorem rowShapeCheck_rep (k:Kind):BRep (rowShapeCheck k) := by
  have ha:=PCMBooleanComp.boolComp _ _ (arity_rep (4+2*tapes k)) (nth_rep 3)
  have ht:BRep (allChecks ((List.range (tapes k)).map (tapeShape k))):=by
    apply allChecks_rep
    intro f hf
    obtain ⟨i,_,rfl⟩:=List.mem_map.mp hf
    exact tapeShape_rep _ _
  exact PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _
    (PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _
      (PCMConjunctionFull.conjunction _ _ (arity_rep _) ha) (typedHot_rep _ _ qWidth_rep))
      (typedHot_rep _ _ nWidth_rep)) ht) (rowOutputShape_rep k)

end ATG.PaperII.PCMRecordWireShape

#print axioms ATG.PaperII.PCMRecordWireShape.inField_rep
#print axioms ATG.PaperII.PCMRecordWireShape.qWidth_rep
#print axioms ATG.PaperII.PCMRecordWireShape.nWidth_rep
#print axioms ATG.PaperII.PCMRecordWireShape.tWidth_rep
#print axioms ATG.PaperII.PCMRecordWireShape.cellsWidth_rep
#print axioms ATG.PaperII.PCMRecordWireShape.typedHot_rep
#print axioms ATG.PaperII.PCMRecordWireShape.tapeShape_rep
#print axioms ATG.PaperII.PCMRecordWireShape.wireOutputRecord_rep
#print axioms ATG.PaperII.PCMRecordWireShape.wireOutputInput_rep
#print axioms ATG.PaperII.PCMRecordWireShape.rowOutputShape_rep
#print axioms ATG.PaperII.PCMRecordWireShape.rowShapeCheck_rep

#print axioms ATG.PaperII.PCMRecordWireShape.searchOutputShape_rep
#print axioms ATG.PaperII.PCMRecordWireShape.decisionOutputShape_rep
