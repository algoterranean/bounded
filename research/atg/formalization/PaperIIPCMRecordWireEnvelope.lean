import PaperIIPCMRecordEnvelope
import PaperIIPCMRecordOutputShape
set_option maxHeartbeats 1200000
set_option maxRecDepth 3000
namespace ATG.PaperII.PCMRecordWireEnvelope
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordOutputShape ConePack
open PCMRecordEnvelope

/-- Input [raw F, encoded genuine rank table, encoded code-row table,
before wire record, after wire record, unary T]. Actual fields from the
before and after packed rows are the sole source of physical data. -/
def atWire (a j:Nat) (w:Word):Word:=nth j (nth a w)

theorem atWire_rep (a j:Nat):WRep (atWire a j):=compose_nth_rep j a

def measureFunction (k:Kind) (a j:Nat):Word→Word:=
  match j with
  | 0=>nth 0
  | 1=>atWire a 0
  | 2=>atWire a 1
  | 3=>nth 2
  | j+4=>if j%2=0 then atWire a (2+j/2) else atWire a (2+tapes k+j/2)

theorem measureFunction_rep (k:Kind) (a j:Nat):WRep (measureFunction k a j) := by
  unfold measureFunction
  split
  · exact nth_rep _
  · exact atWire_rep _ _
  · exact atWire_rep _ _
  · exact nth_rep _
  · split <;> exact atWire_rep _ _

def measureWire (k:Kind) (a:Nat):Word→Word:=
  packFields (List.ofFn (fun j:Fin (4+2*tapes k)=>measureFunction k a j.val))

theorem measureWire_rep (k:Kind) (a:Nat):WRep (measureWire k a) := by
  apply packFields_rep
  intro f hf
  obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hf
  rw [List.getElem_ofFn] at he
  rw [←he]
  exact measureFunction_rep _ _ _

def outPairRecord (k:Kind) (a:Nat):Word→Word:=
  packFields [atWire a (2+2*tapes k),atWire a (3+2*tapes k)]

theorem outPairRecord_rep (k:Kind) (a:Nat):WRep (outPairRecord k a) := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl <;> exact atWire_rep _ _

def outInput (k:Kind) (a:Nat) (w:Word):Word:=
  pairRaw (nth 5 w++[true]) (outPairRecord k a w)

theorem outInput_rep (k:Kind) (a:Nat):WRep (outInput k a) :=
  PCMPairFull.pair _ _ (ProducerClockFields.append_rep _ _ (nth_rep 5) (ProducerBasic.const_rep _)) (outPairRecord_rep _ _)

def payload (k:Kind) (a:Nat) (w:Word):Word:=if k=.search then outPayload (outInput k a w) else []

theorem payload_rep (k:Kind) (a:Nat):WRep (payload k a) := by
  cases k
  · exact PCMWordCompFull.wordComp outPayload (outInput .search a) outPayload_rep (outInput_rep _ _)
  · exact ProducerBasic.const_rep []

def wireEnvelope (k:Kind):Word→Word:=packFields [measureWire k 3,measureWire k 4,payload k 3,payload k 4,nth 1]

theorem wireEnvelope_rep (k:Kind):WRep (wireEnvelope k) := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl|rfl|rfl
  · exact measureWire_rep _ _
  · exact measureWire_rep _ _
  · exact payload_rep _ _
  · exact payload_rep _ _
  · exact nth_rep _

def wireStepCheck (k:Kind) (w:Word):Bool:=stepEnvelopeCheck k (wireEnvelope k w)

theorem wireStepCheck_rep (k:Kind):BRep (wireStepCheck k):=
  PCMBooleanComp.boolComp (stepEnvelopeCheck k) (wireEnvelope k) (stepEnvelopeCheck_rep k) (wireEnvelope_rep k)

end ATG.PaperII.PCMRecordWireEnvelope

#print axioms ATG.PaperII.PCMRecordWireEnvelope.atWire_rep
#print axioms ATG.PaperII.PCMRecordWireEnvelope.measureFunction_rep
#print axioms ATG.PaperII.PCMRecordWireEnvelope.measureWire_rep
#print axioms ATG.PaperII.PCMRecordWireEnvelope.outPairRecord_rep
#print axioms ATG.PaperII.PCMRecordWireEnvelope.outInput_rep
#print axioms ATG.PaperII.PCMRecordWireEnvelope.payload_rep
#print axioms ATG.PaperII.PCMRecordWireEnvelope.wireEnvelope_rep
#print axioms ATG.PaperII.PCMRecordWireEnvelope.wireStepCheck_rep
