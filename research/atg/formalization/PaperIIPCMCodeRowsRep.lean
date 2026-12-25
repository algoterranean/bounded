import PaperIIPCMCodeRows
set_option maxHeartbeats 200000
namespace ATG.PaperII.PCMCodeRows
open PaperI.Native PCMKernelClosure PCMTraceDims PCMRecordSlices PCMRecordLengthOrder
open PCMRecordFields PCMRecordCompose PCMRecordCodeRow ConePack
open PCMCodeShape

theorem bodyAt_rep:WRep bodyAt:=PCMWordCompFull.wordComp body right body_rep PCMRight.right_rep
theorem widthAt_rep:WRep widthAt:=PCMWordCompFull.wordComp widthW right widthW_rep PCMRight.right_rep
theorem rowWidthAt_rep (k:Kind):WRep (rowWidthAt k):=
  PCMWordCompFull.wordComp (rowWidthW k) right (rowWidthW_rep k) PCMRight.right_rep
theorem rowOffset_rep (k:Kind):WRep (rowOffset k):=mulWord_rep left (rowWidthAt k) PCMLeft.left_rep (rowWidthAt_rep k)
theorem chunk_rep (k:Kind):WRep (chunk k):=
  takeBy_rep (rowWidthAt k) (dropBy (rowOffset k) bodyAt) (rowWidthAt_rep k)
    (dropBy_rep (rowOffset k) bodyAt (rowOffset_rep k) bodyAt_rep)
theorem destBits_rep (k:Kind):WRep (destBits k):=takeBy_rep widthAt (chunk k) widthAt_rep (chunk_rep k)
theorem actionOffset_rep (j:Nat):WRep (actionOffset j):=addWord_rep widthAt _ widthAt_rep (ProducerBasic.const_rep _)
theorem actionBits_rep (k:Kind) (j:Nat):WRep (actionBits k j):=
  takeBy_rep (fun _=>[true,true]) (dropBy (actionOffset j) (chunk k))
    (ProducerBasic.const_rep _) (dropBy_rep _ _ (actionOffset_rep j) (chunk_rep k))
theorem rowRecord_rep (k:Kind):WRep (rowRecord k):=by
  apply packFields_rep
  intro f hf
  rcases List.mem_cons.mp hf with rfl|hf
  · exact destBits_rep k
  · obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hf
    exact actionBits_rep k j

#print axioms bodyAt_rep
#print axioms widthAt_rep
#print axioms rowWidthAt_rep
#print axioms rowOffset_rep
#print axioms chunk_rep
#print axioms destBits_rep
#print axioms actionOffset_rep
#print axioms actionBits_rep
#print axioms rowRecord_rep
end ATG.PaperII.PCMCodeRows
