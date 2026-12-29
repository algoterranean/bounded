import ActualManuscript2463
import ActualTruth2457
import FixedExecRepair

/-! Everything except one genuine dynamic physical stage body is now
kernel-checked. The corrected tape-equivalence implementation contract
is explicit; do not label these manuscript BRCP-alone theorems yet. -/
namespace ATG.PaperII.BatchPhysical2451
open ATG.AdviceNative2431
open ATG.PaperII.BatchRuntime2449 (legalGenerator)
open ATG.PaperII.BatchRegion2460
open ATG.PaperII.FixedPack2457 (actual_fixed_stage_truth)
open ATG.PaperII.BatchPhysical2459 (BodyEquiv MalformedEquiv local_exec_equiv bad_exec_equiv)
open BatchRuntime2443 (nativeChecker concretePack)
open BatchModel (BRCP GlobalSafety)
open PCMEnum (Routine)
open PNP.TM (TM)
open PNP.Complexity
open ATG.SevenNativeTheory2423
open ATG.PaperII.ExactSourceTransfer2434
open Filter
noncomputable section

theorem actualNativeData_body_only {s:Nat}(body:TM s)(r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack unaryP)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (C e C' e':Nat)(hb:BodyEquiv body r (stageBudget r C e))
    (hm:MalformedEquiv body C' e'):
    ∃ U:Ultrafilter Nat,Nonempty (NativeSolverData U):=
  actualNativeData_of_guarded body r
    (manuscript_to_guarded r (actualFixedPairCompiler r) br)
    (fun U hu=>actual_fixed_stage_truth r U hu safe)
    (local_exec_equiv body r C e hb) (bad_exec_equiv body C' e' hm)

theorem U2_body_only {s:Nat}(body:TM s)(r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack unaryP)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (C e C' e':Nat)(hb:BodyEquiv body r (stageBudget r C e))
    (hm:MalformedEquiv body C' e'):
    ¬ProvableWith S2PlusExtra (.not BinaryTDec):=by
  obtain ⟨U,⟨D⟩⟩:=actualNativeData_body_only body r br safe C e C' e' hb hm
  exact U2_of_native_solver U D

theorem I3_body_only {s:Nat}(body:TM s)(r:Routine)
    (br:BRCP (nativeChecker r) legalGenerator concretePack unaryP)
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H)
    (C e C' e':Nat)(hb:BodyEquiv body r (stageBudget r C e))
    (hm:MalformedEquiv body C' e') (hne:PneqNP):
    ¬ProvableWith S2PlusExtra BinaryTDec ∧ ¬ProvableWith S2PlusExtra (.not BinaryTDec):=by
  obtain ⟨U,⟨D⟩⟩:=actualNativeData_body_only body r br safe C e C' e' hb hm
  exact I3_of_native_solver U D hne

#print axioms actualNativeData_body_only
#print axioms U2_body_only
#print axioms I3_body_only
end
end ATG.PaperII.BatchPhysical2451
