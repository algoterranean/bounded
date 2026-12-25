import PaperIIPCMPermitTableAdapter
import PaperIIPCMParamTable

namespace ATG.PaperII.PCMPermitTableFull
open PaperI.Native PCMPermitTableAlgebra PCMKernelClosure

/-- Actual native parameter-preserving bounded table compiler in
the permit's index-first convention. No remaining compiler premise. -/
theorem table : PTable := PCMPermitTableAdapter.adapt PCMParamTable.table

theorem table_rep (f:Word→Word)(hf:WRep f):
    WRep (paramTable f) := table f hf

#print axioms table
#print axioms table_rep
end ATG.PaperII.PCMPermitTableFull
