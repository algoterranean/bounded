import PaperIIPCMFullClockAggregate
import PaperIIPCMPermitTableFull
namespace ATG.PaperII.PCMFullClockAggregate
open PaperI.Native PCMKernelClosure
/-- Actual complete native full-clock check; the parameterized table
compiler is now an established native kernel, not a premise. -/
theorem clockCheck_native : BRep clockCheck :=
  clockCheck_rep PCMPermitTableFull.table
#print axioms clockCheck_native
end ATG.PaperII.PCMFullClockAggregate
