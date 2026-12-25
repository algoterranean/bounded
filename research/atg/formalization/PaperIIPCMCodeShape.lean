import PaperIIPCMTraceDimArithmetic
/-! Native literal code header, exact marked body shape, and dynamic
row slices. The shape check rejects malformed marker/length/header
before row legality; actual per-row legality is a separate predicate. -/
set_option maxHeartbeats 100000
set_option maxRecDepth 1000
namespace ATG.PaperII.PCMCodeShape
open PaperI.Native PCMKernelClosure PCMTraceDims PCMRecordSlices PCMRecordLengthOrder
open PCMRecordHeadStep PCMRecordLocal PCMRecordFields ConePack PCMEnum

def qWord : Word→Word:=unaryOf (fun E=>left (strip E))
def qPlus : Word→Word:=fun E=>qWord E++[true]
def body : Word→Word:=dropBy qPlus strip

def widthW (E:Word):Word:=wordAt (qWord E).length++[true]
def rowWidthW (k:Kind):Word→Word:=addWord widthW (fun _=>List.replicate (2*fields k) true)
def rowsW (k:Kind):Word→Word:=mulWord qWord (fun _=>List.replicate (scans k) true)
def bodyWidth (k:Kind):Word→Word:=mulWord (rowsW k) (rowWidthW k)
def rebuilt (E:Word):Word:=mark (qWord E++[false]++body E)

def positiveQ (E:Word):Bool:=Bool.not (BEq.beq (qWord E) ([]:Word))
def rebuiltOK (E:Word):Bool:=PCMRecordHeadStep.eqW rebuilt (fun w:Word=>w) E
def bodyLengthOK (k:Kind) (E:Word):Bool:=PCMRecordLocal.lengthEq (PCMKernelClosure.pairRaw (bodyWidth k E) (body E))
def shape (k:Kind) (E:Word):Bool:=Bool.and (Bool.and (positiveQ E) (rebuiltOK E)) (bodyLengthOK k E)

end ATG.PaperII.PCMCodeShape
