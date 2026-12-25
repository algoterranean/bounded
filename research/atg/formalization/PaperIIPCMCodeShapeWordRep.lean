import PaperIIPCMCodeShape
set_option maxHeartbeats 100000
set_option maxRecDepth 1000
namespace ATG.PaperII.PCMCodeShape
open PaperI.Native PCMKernelClosure PCMTraceDims PCMRecordSlices PCMRecordLengthOrder
open PCMRecordHeadStep PCMRecordLocal PCMRecordFields ConePack PCMEnum

theorem qWord_rep : WRep qWord:=unaryOf_rep (fun E=>left (strip E)) (PCMWordCompFull.wordComp left strip PCMLeft.left_rep PCMStrip.strip_rep)
theorem qPlus_rep : WRep qPlus:=ProducerClockFields.append_rep qWord (fun _=>[true]) qWord_rep (ProducerBasic.const_rep [true])
theorem body_rep:WRep body:=dropBy_rep qPlus strip qPlus_rep PCMStrip.strip_rep
theorem widthW_rep : WRep widthW:=ProducerClockFields.append_rep (fun E=>wordAt (qWord E).length) (fun _=>[true])
  (PCMWordCompFull.wordComp (fun w=>wordAt w.length) qWord PCMOrdinalFull.wordAt_rep qWord_rep) (ProducerBasic.const_rep [true])
theorem rowWidthW_rep (k:Kind):WRep (rowWidthW k):=addWord_rep widthW (fun _=>List.replicate (2*fields k) true) widthW_rep (ProducerBasic.const_rep _)
theorem rowsW_rep (k:Kind):WRep (rowsW k):=mulWord_rep qWord (fun _=>List.replicate (scans k) true) qWord_rep (ProducerBasic.const_rep _)
theorem bodyWidth_rep (k:Kind):WRep (bodyWidth k):=mulWord_rep (rowsW k) (rowWidthW k) (rowsW_rep k) (rowWidthW_rep k)
theorem rebuilt_rep : WRep rebuilt:=PCMWordCompFull.wordComp mark (fun E=>qWord E++[false]++body E) PCMMarker.marker_rep
  (ProducerClockFields.append_rep (fun E=>qWord E++[false]) body (ProducerClockFields.append_rep qWord (fun _=>[false]) qWord_rep (ProducerBasic.const_rep [false])) body_rep)

#print axioms qWord_rep
#print axioms qPlus_rep
#print axioms body_rep
#print axioms widthW_rep
#print axioms rowWidthW_rep
#print axioms rowsW_rep
#print axioms bodyWidth_rep
#print axioms rebuilt_rep
end ATG.PaperII.PCMCodeShape
