import PaperIIPCMGlobalTraceExact
import PaperIIPCMRecordWireDecode
import PaperIIPCMRecordWireEnvelopeExact
namespace ATG.PaperII.PCMGlobalTrace
open PaperI.Native PCMKernelClosure PCMRecordWireShape PCMRecordWireDecode PCMRecordWireEnvelopeExact
open PCMRecordWireEnvelope PCMWireFields

theorem shape_contract (k:Kind):ShapeExact k (rowShapeCheck k) :=by
  intro q n T z hg
  exact rowShape_decodeSome k q n T z hg

theorem step_contract (k:Kind):StepExact k :=by
  intro C E F T z z' c d hC hz hz'
  exact wireStepCheck_exact k T E F C c d z z' hC hz hz'

def nativeCheck (k:Kind):Word→Bool:=traceCheck k (rowShapeCheck k)
theorem nativeCheck_rep (k:Kind):BRep (nativeCheck k):=
  traceCheck_rep k _ (rowShapeCheck_rep k)

theorem nativeCheck_decoded (k:Kind) (E F w:Word) (C:Code) (T:Nat) (R:List Word) (Z:List WireRow)
    (hC:parseMarked k E=some C) (hU:unpackTrace k C.q F.length T w=some (R,Z)):
    nativeCheck k (ctx C.q F T w (ConePack.encode (rankRows C.q))
      (ConePack.encode (C.rows.map (PCMRecordCanonical.codeRecord C.q))))=true ↔
    ∃ cs,decodeList (decodeWire k C.q F.length T) Z=some cs ∧ RowsSem k (some C) F T cs :=
  traceCheck_decoded k _ (shape_contract k) (step_contract k) E F w C T R Z hC hU

#print axioms shape_contract
#print axioms step_contract
#print axioms nativeCheck_rep
#print axioms nativeCheck_decoded
end ATG.PaperII.PCMGlobalTrace
