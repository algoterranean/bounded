import PaperIIPCMCodeCap
import PaperIIPCMPermitTableFull
/-! Actual native ordinary Boolean parser for arbitrary marked code.
The binary cap and generic parameterized table are both genuine native
representatives, so no interpreter or table premise remains. -/
namespace ATG.PaperII.PCMCodeParseFull
open PaperI.Native PCMKernelClosure

theorem valid_rep (k:Kind):BRep (PCMCodeParse.valid k):=
  PCMCodeCap.valid_rep PCMPermitTableFull.table k

theorem parseFlag_rep (k:Kind):BRep (fun E=>(parseMarked k E).isSome):=
  PCMCodeCap.parseFlag_rep PCMPermitTableFull.table k

#print axioms valid_rep
#print axioms parseFlag_rep
end ATG.PaperII.PCMCodeParseFull
