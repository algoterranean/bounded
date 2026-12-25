import PaperIISourceReducedClosure
/-! Exact comparison of the reduced source closure interfaces.
No stronger residual assumption is silently introduced. -/
namespace ATG.PaperII.SourceClosureAudit
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.SourceMarkerClosure ATG.PaperII.SourceReducedClosure
open ATG.PaperII.LiteralVPVSourceHull
open ATG.GrammarVPVFormation

theorem kernels_from_CNClosed (U : Large PaperI.Native.Bits) (g : Nat→Routine)
    (cl:CNClosed U g) : RemainingKernels U g := by
  refine ⟨cl.formed Code.plus,cl.formed Code.times,cl.formed Code.fSE,cl.le,cl.bit,?_,?_,?_⟩
  · intro k arg p t _
    exact cl.formed (.comp p t)
  · intro k arg p t _
    exact cl.formed (.mini p t)
  · intro k arg f h t _ _
    exact cl.formed (.recursion f h t)

theorem kernels_iff (U : Large PaperI.Native.Bits) (g : Nat→Routine) (hg:Covers g) :
    RemainingKernels U g ↔ CNClosed U g :=
  ⟨cnClosure U g hg,kernels_from_CNClosed U g⟩

def records_from_CanonicalClosure (P : Problem) (cl:CanonicalClosure P) : RemainingRecords P :=
  ⟨cl.representedCode,cl.representedTime,cl.representedTrace,cl.representedClock⟩

theorem records_iff (P : Problem) (hg:Covers P.g) (hh:Covers P.h) :
    RemainingRecords P ↔ CanonicalClosure P :=
  ⟨recordClosure P hg hh,records_from_CanonicalClosure P⟩

#print axioms kernels_from_CNClosed
#print axioms kernels_iff
#print axioms records_iff
#print axioms ATG.PaperII.SourceOutputTransform.acc_bound
#print axioms ATG.PaperII.SourceOutputTransform.fold_bound
#print axioms ATG.PaperII.SourceDegree.replicate_append
end ATG.PaperII.SourceClosureAudit
