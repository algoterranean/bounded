import BRCPData2463
import ActualNames2458

/-! The actual names are now discharged without any representability
hypothesis, using D2458's proved WRep-to-formed compilation. What remains
is the genuine guarded fixed-stage receipt verdict and construction of
the linked physical machine. -/
namespace ATG.PaperII.BatchPhysical2451
open ATG.AdviceNative2431
open ATG.PaperII.BatchRuntime2449 (legalGenerator feasible)
open BatchRuntime2443 (nativeChecker concretePack)
open BatchModel (BRCP Unbounded)
open PCMEnum (Routine)
open PNP.TM (TM)
open Filter
noncomputable section

theorem actualNativeData_of_linked {s:Nat}(body:TM s)(U:Ultrafilter Nat)
    (hu:Unbounded (PCMFiniteModel.asLarge U))
    (H:LinkedSound body U):Nonempty (NativeSolverData U):=
  nativeData_of_linked body U hu (actual_names2458 body U) H

theorem actualNativeData_of_guarded {s:Nat}(body:TM s)(r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack (feasible r))
    (truth:∀ U:Ultrafilter Nat,Unbounded (PCMFiniteModel.asLarge U) → FixedStageTruth r U)
    (run:LocalExec body r)(bad:BadExec body):
    ∃ U:Ultrafilter Nat,Nonempty (NativeSolverData U):=
  nativeData_of_guarded body r br (actual_names2458 body) truth run bad

#print axioms actualNativeData_of_linked
#print axioms actualNativeData_of_guarded
end
end ATG.PaperII.BatchPhysical2451
