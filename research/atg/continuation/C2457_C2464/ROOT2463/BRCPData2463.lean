import GuardedLinked2463
import AdviceI3Solver2455

namespace ATG.PaperII.BatchPhysical2451
open ATG.AdviceNative2431
open ATG.PaperII.BatchRuntime2449 (legalGenerator feasible)
open BatchRuntime2443 (nativeChecker concretePack)
open BatchModel (BRCP Unbounded)
open PCMEnum (Routine)
open PNP.TM (TM)
open Filter
open PNP.Complexity
open ATG.SevenNativeTheory2423
open ATG.PaperII.ExactSourceTransfer2434
noncomputable section

/-- The actual guarded ultrafilter and actual roster coverage satisfy
exactly the coordinate premise required by the final assembly. -/
theorem guarded_coverage_type (r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack (feasible r)):
    ∃ U:Ultrafilter Nat,Unbounded (PCMFiniteModel.asLarge U) ∧ FixedCoverage r U:=by
  obtain ⟨U,hu,hc⟩:=actual_guarded_coverage r br
  exact ⟨U,hu,hc⟩

/-- Expose only the concrete remaining machine and stage obligations.
This theorem is an assembly checkpoint, NOT the BRCP-alone headline. -/
theorem nativeData_of_guarded {s:Nat}(body:TM s)(r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack (feasible r))
    (names:∀ U:Ultrafilter Nat,Names body U)
    (truth:∀ U:Ultrafilter Nat,Unbounded (PCMFiniteModel.asLarge U) → FixedStageTruth r U)
    (run:LocalExec body r)(bad:BadExec body):
    ∃ U:Ultrafilter Nat,Nonempty (NativeSolverData U):=by
  obtain ⟨U,hu,cov⟩:=guarded_coverage_type r br
  exact ⟨U,nativeData_of_linked body U hu (names U)
    (linkedSound_of_stages body r U hu cov (truth U hu) run bad)⟩

#print axioms guarded_coverage_type
#print axioms nativeData_of_guarded
end
end ATG.PaperII.BatchPhysical2451
