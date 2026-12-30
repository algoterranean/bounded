import ActualManuscript2463
import FixedExecRepair

namespace ATG.PaperII.BatchPhysical2451
open ATG.AdviceNative2431
open ATG.PaperII.BatchRuntime2449 (legalGenerator)
open ATG.PaperII.BatchRegion2460 (unaryP)
open ATG.PaperII.FixedPack2457 (LiftFields)
open BatchRuntime2443 (nativeChecker concretePack)
open BatchModel (BRCP GlobalSafety)
open PCMEnum (Routine)
open PNP.TM (TM)
open PNP.Complexity
open ATG.SevenNativeTheory2423
open ATG.PaperII.ExactSourceTransfer2434
open Filter
noncomputable section

/-- Exact local implementation checkpoint for the two pending claims.
These two stage implementation fields and lift are explicitly retained
until checked; this is not the BRCP-alone manuscript headline. -/
theorem U2_remaining {s:Nat}(body:TM s)(r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack unaryP)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (lifts:∀ U:Ultrafilter Nat,LiftFields r U)
    (run:LocalExec body r)(bad:BadExec body):
    ¬ProvableWith S2PlusExtra (.not BinaryTDec):=by
  obtain ⟨U,⟨D⟩⟩:=actualNativeData_of_manuscript body r br safe lifts run bad
  exact U2_of_native_solver U D

theorem I3_remaining {s:Nat}(body:TM s)(r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack unaryP)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (lifts:∀ U:Ultrafilter Nat,LiftFields r U)
    (run:LocalExec body r)(bad:BadExec body)(hne:PneqNP):
    ¬ProvableWith S2PlusExtra BinaryTDec ∧ ¬ProvableWith S2PlusExtra (.not BinaryTDec):=by
  obtain ⟨U,⟨D⟩⟩:=actualNativeData_of_manuscript body r br safe lifts run bad
  exact I3_of_native_solver U D hne

#print axioms U2_remaining
#print axioms I3_remaining
end
end ATG.PaperII.BatchPhysical2451
