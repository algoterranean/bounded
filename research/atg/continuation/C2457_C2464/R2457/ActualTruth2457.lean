import LiftLink2457
import ActualLift2469
namespace ATG.PaperII.FixedPack2457
open BatchModel (Raw val GlobalSafety Unbounded)
open BatchRuntime2443 (nativeChecker)
open RawGuard2461 (native_lift_residual_legal)
open PCMEnum (Routine)
open Filter
noncomputable section

theorem actual_lift_compiler : ∃ f:Raw→Raw,PCMKernelClosure.WRep f ∧ LiftCompiler f:=by
  obtain ⟨f,hf,he⟩:=native_lift_residual_legal
  refine ⟨f,hf,?_⟩
  intro L i F A hlegal hindex hval
  obtain ⟨w,hw,_⟩:=(RawParser.verify_iff _ _).mp hval
  have hi:i<L.length:=by
    by_contra hn
    rw [List.getElem?_eq_none (by omega)] at hindex
    contradiction
  rw [←hw]
  exact he L i w hlegal hi

theorem actual_fixed_stage_truth (r:Routine)(U:Ultrafilter Nat)
    (uu:Unbounded (PCMFiniteModel.asLarge U))
    (safe:GlobalSafety (nativeChecker r) PCMClockedChecker.H):
    BatchPhysical2451.FixedStageTruth r U:=by
  obtain ⟨f,hf,he⟩:=actual_lift_compiler
  exact signed_truth_of_lifts r U uu safe (actual_lift_fields r U f hf he)

#print axioms actual_lift_compiler
#print axioms actual_fixed_stage_truth
end
end ATG.PaperII.FixedPack2457
