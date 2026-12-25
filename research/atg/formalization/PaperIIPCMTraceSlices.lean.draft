import PaperIIPCMTraceDimsCore
set_option maxHeartbeats 500000
namespace ATG.PaperII.PCMTraceDims
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordLocal ConePack PCMRecordCompose
open PCMRecordHeadStep PCMRecordSlices PCMRecordLengthOrder PCMUnaryProduct PCMEnum
def traceRaw (w:Word):Word:=strip (nth 3 w)
theorem traceRaw_rep:WRep traceRaw:=
  PCMWordCompFull.wordComp strip (nth 3) PCMStrip.strip_rep (nth_rep 3)

def rankRaw:Word→Word:=takeBy rankLength traceRaw
def rowOffset (k:Kind):Word→Word:=addWord rankLength (mulWord (rowLength k) (nth 4))
def rowRaw (k:Kind):Word→Word:=takeBy (rowLength k) (dropBy (rowOffset k) traceRaw)
theorem rankRaw_rep:WRep rankRaw:=takeBy_rep rankLength traceRaw rankLength_rep traceRaw_rep
theorem rowOffset_rep (k:Kind):WRep (rowOffset k):=
  addWord_rep rankLength (mulWord (rowLength k) (nth 4)) rankLength_rep (mulWord_rep (rowLength k) (nth 4) (rowLength_rep k) (nth_rep 4))
theorem rowRaw_rep (k:Kind):WRep (rowRaw k):=
  takeBy_rep (rowLength k) (dropBy (rowOffset k) traceRaw) (rowLength_rep k) (dropBy_rep (rowOffset k) traceRaw (rowOffset_rep k) traceRaw_rep)

def traceShape (k:Kind) (w:Word):Bool:=
  eqW (fun w=>mark (traceRaw w)) (nth 3) w &&
  PCMRecordLocal.lengthEq (pairRaw (traceLength k w) (traceRaw w))
theorem traceShape_rep (k:Kind):BRep (traceShape k):=
  PCMConjunctionFull.conjunction _ _
    (eqW_rep (fun w=>mark (traceRaw w)) (nth 3) (PCMWordCompFull.wordComp mark traceRaw PCMMarker.marker_rep traceRaw_rep) (nth_rep 3))
    (PCMBooleanComp.boolComp PCMRecordLocal.lengthEq (fun w=>pairRaw (traceLength k w) (traceRaw w)) PCMRecordLocal.lengthEq_rep
      (PCMPairFull.pair (traceLength k) traceRaw (traceLength_rep k) traceRaw_rep))


#print axioms rankRaw_rep
#print axioms rowRaw_rep
#print axioms traceShape_rep
end ATG.PaperII.PCMTraceDims
