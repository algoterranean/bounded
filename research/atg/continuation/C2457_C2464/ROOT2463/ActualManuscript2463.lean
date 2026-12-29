import ActualData2463
import ActualCoverage
import RepresentedNegative2457

/-! The exact manuscript unary-P coverage premise and actual original
global safety, with all representation and fixed-region compiler
obligations discharged. The only remaining inputs for I3/U2 are the
genuine physical stage body and exact residual selector-witness lift. -/
namespace ATG.PaperII.BatchPhysical2451
open ATG.AdviceNative2431
open ATG.PaperII.BatchRuntime2449 (legalGenerator feasible)
open ATG.PaperII.BatchRegion2460
open ATG.PaperII.FixedPack2457 (LiftFields signed_truth_of_lifts)
open BatchRuntime2443 (nativeChecker concretePack)
open BatchModel (BRCP Unbounded GlobalSafety)
open PCMEnum (Routine)
open PNP.TM (TM)
open Filter
noncomputable section

theorem actualNativeData_of_manuscript {s:Nat}(body:TM s)(r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack unaryP)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (lifts:∀ U:Ultrafilter Nat,LiftFields r U)
    (run:LocalExec body r)(bad:BadExec body):
    ∃ U:Ultrafilter Nat,Nonempty (NativeSolverData U):=
  actualNativeData_of_guarded body r
    (manuscript_to_guarded r (actualFixedPairCompiler r) br)
    (fun U hu=>signed_truth_of_lifts r U hu safe (lifts U)) run bad

#print axioms actualNativeData_of_manuscript
end
end ATG.PaperII.BatchPhysical2451
