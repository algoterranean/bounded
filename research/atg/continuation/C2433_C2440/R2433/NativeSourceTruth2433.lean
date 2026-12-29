import NativeFixedNegative2433
import PaperIISourceMCVP1070

/-! Actual old source coordinate model carries all standard-true old
bounded matrices, literal TV0, and hence the full fixed-code prime-anchored
proper resource family. The source is any actual CN-closed represented
routine hull, not an assumed model of the target theory or SAT sentence. -/
namespace PaperI.Seven.NativeSourceTruth2433
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.SourceFiniteEnv1070 ATG.PaperII.SourceMCVP1070
open ATG.PaperII.SourceOldBinding1069 ATG.PaperII.LiteralVPVSourceHull
open PaperI.Seven.NativeOldTruth2425 PaperI.Seven.NativeFixedNegative2433
noncomputable section
set_option maxHeartbeats 1200000

theorem old_source_true_bounded (U : Large PaperI.Native.Bits)
    (g : Nat → Routine) (cl : CNClosed U g) :
    Satisfies (oldModel U g cl) TrueOldBoundedAxiom := by
  intro z hz n s
  rcases hz with ⟨phi,rfl,hphi⟩
  change Eval (oldModel U g cl) n s phi
  apply (all_old_bounded_env U g cl phi n s).mpr
  exact U.mono (fun x _ => (std_bounded_compare _ _ phi).mpr (hphi _ _)) U.whole

theorem old_source_augmentedTV0 (U : Large PaperI.Native.Bits)
    (g : Nat → Routine) (cl : CNClosed U g) :
    Satisfies (oldModel U g cl) (OldTruthExtension TV0Axiom) := by
  intro z hz n s
  rcases hz with hv | ht
  · exact old_satisfies_TV0 U g cl z hv n s
  · exact old_source_true_bounded U g cl z ht n s

theorem old_source_fixed_union (U : Large PaperI.Native.Bits)
    (g : Nat → Routine) (cl : CNClosed U g)
    (p : Nat) (hp : 0<p) :
    Satisfies (oldModel U g cl) (FixedProperUnion p) :=
  augmented_TV0_models_fixed_union p hp _ (old_source_augmentedTV0 U g cl)

#print axioms old_source_true_bounded
#print axioms old_source_augmentedTV0
#print axioms old_source_fixed_union
end
end PaperI.Seven.NativeSourceTruth2433
