import PaperIITraceTotalCore
import PaperIITraceBound
/-! Discharge the last elementary arithmetic bound of the verified
native row-stream construction. No ordinary kernel or row law is
assumed here; this is the actual original producer representability. -/
namespace ATG.PaperII.TraceTotal
open PaperI.Native
open Loader (Legal)
open PCMNormalizeSearch (TotalRaw)
open ProducerTraceLayout (rowStream)
theorem fixed_raw (k:Kind) (C:Code) (d:Nat) (hC:Legal k C):TotalRaw (rowStream k C d):=
  TraceTotalCore.fixed_raw TraceBound.bound k C d hC

theorem fixedRows : ProducerTraceLayout.FixedRows :=
  TraceTotalCore.fixedRows TraceBound.bound

theorem produce : ∀ r,PCMKernelClosure.WRep (PCMKernelClosure.makeKernel r):=
  TraceTotalCore.produce TraceBound.bound
#print axioms fixed_raw
#print axioms fixedRows
#print axioms produce
end ATG.PaperII.TraceTotal
