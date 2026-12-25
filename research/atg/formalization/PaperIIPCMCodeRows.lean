import PaperIIPCMCodeShapeExact
import PaperIIPCMCodeShapeWordRep
/-! Indexed literal native code row slicing on (unary row index, marked
code). Every row is sliced from the actual raw code; the dynamic width
and offset are actual native unary length computations. -/
set_option maxHeartbeats 200000
namespace ATG.PaperII.PCMCodeRows
open PaperI.Native PCMKernelClosure PCMTraceDims PCMRecordSlices PCMRecordLengthOrder
open PCMRecordFields PCMRecordCompose PCMRecordCodeRow ConePack
open PCMCodeShape

def bodyAt (w:Word):Word:=body (right w)
def widthAt (w:Word):Word:=widthW (right w)
def rowWidthAt (k:Kind) (w:Word):Word:=rowWidthW k (right w)
def rowOffset (k:Kind):Word→Word:=mulWord left (rowWidthAt k)
def chunk (k:Kind):Word→Word:=takeBy (rowWidthAt k) (dropBy (rowOffset k) bodyAt)
def destBits (k:Kind):Word→Word:=takeBy widthAt (chunk k)
def actionOffset (j:Nat):Word→Word:=addWord widthAt (fun _=>List.replicate (2*j) true)
def actionBits (k:Kind) (j:Nat):Word→Word:=takeBy (fun _=>[true,true]) (dropBy (actionOffset j) (chunk k))
def rowRecord (k:Kind):Word→Word:=packFields (destBits k::(List.range (fields k)).map (actionBits k))

def input (q:Nat) (D:Word) (i:Nat):Word:=
  pairRaw (List.replicate i true) (mark (List.replicate q true++[false]++D))

end ATG.PaperII.PCMCodeRows
