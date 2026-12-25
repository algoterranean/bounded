import PaperIIPCMCodeShapeWordRep
set_option maxHeartbeats 400000
namespace ATG.PaperII.PCMCodeShape
open PaperI.Native PCMKernelClosure PCMTraceDims PCMRecordSlices PCMRecordLengthOrder
open PCMRecordHeadStep PCMRecordLocal PCMRecordFields ConePack PCMEnum

theorem shape_rep (k:Kind):BRep (shape k):=by
  have hpos:BRep (fun E=> !(qWord E==[])):=PCMBooleanClosure.complement (fun E=>eqConst [] (qWord E))
    (PCMBooleanComp.boolComp (eqConst []) qWord (eqConst_rep []) qWord_rep)
  have heq:=eqW_rep rebuilt id rebuilt_rep PCMIdentity.identity_rep
  have hlen:BRep (fun E=>lengthEq (pairRaw (bodyWidth k E) (body E))):=PCMBooleanComp.boolComp lengthEq (fun E=>pairRaw (bodyWidth k E) (body E))
    lengthEq_rep (PCMPairFull.pair (bodyWidth k) body (bodyWidth_rep k) body_rep)
  exact PCMConjunctionFull.conjunction (fun E=>(!(qWord E==[])) && eqW rebuilt id E) (fun E=>lengthEq (pairRaw (bodyWidth k E) (body E)))
    (PCMConjunctionFull.conjunction (fun E=> !(qWord E==[])) (eqW rebuilt id) hpos heq) hlen

#print axioms shape_rep
end ATG.PaperII.PCMCodeShape
