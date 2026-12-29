import SevenNativeTheory2423
import IOUSNative
import IOUSStrictCook
import NativeBounded2422
import PaperIIBinarySATFinal1071

/-! Exact native T2 proof assembly, currently with the two computational
interfaces not yet eliminated: general formed strict Cook compiler and
the standard bounded NP-verifier closure under NP=coNP. It uses the
actual IO-US PCM model, not an assumed model of D or T2.
-/
namespace ATG.PaperII.T2NativeAssembly2423
open ATG.SevenNativeTheory2423
open ATG.PaperII.IOUSNative2421 ATG.PaperII.IOUSStrictCook2421
open ATG.PaperII.FullBoundedTransfer2422
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVProof ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.PaperII.SourceModel ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII.SourceMarkerClosure
open ATG.PaperII.BinaryCarrier1071 ATG.PaperII.BinaryStructure1071
open ATG.PaperII.BinaryBridge1071 ATG.PaperII.BinaryCNCompiler1071
open ATG.PaperII.BinarySourceTerms1071 ATG.PaperII.BinarySharpSAT1071
open ATG.PaperII.BinarySATFinal1071 ATG.PaperII.OrdinaryTV0Independence1070
open ATG.PaperII.OrdinaryOldTotal1070 ATG.PaperII.SourceOldBinding1069
open ATG.PaperII.PCMClosure ATG.PaperII.PCMFinite ATG.PaperII.PCMFiniteModel
open ATG.PaperII.PCMClockedChecker
open PNP.Complexity
noncomputable section
set_option maxHeartbeats 2500000
abbrev Bits := PaperI.Native.Bits

/-- Fixed native Cook compiler+decoder on actual represented binary terms.
No target-model truth of a strict existential or of D is included.
The source module IOUSStrictCook supplies the semantic lemma when this
actual computational representability interface has been proved. -/
def StrictCompiler : Prop :=
  ∀ (U : Large Bits) (g : Nat → Routine) (C : BClosed U g), Covers g →
    ∀ {n : Nat} (t : Term n) (p : OpenFormula (n+1))
      (r : Fin n → Bits → Nat), (∀ j, BRep U g (r j)) →
      Nonempty (StrictCook U g t p r)

/-- Actual model assembly under the two explicit unresolved compiler and
standard verifier interfaces. This is not yet I4 under NP=coNP alone. -/
theorem io_T2_model_with_interfaces
    (io : IOUS V FP H) (cook : StrictCompiler)
    (hPH : BoundedVerifierClosure) :
    ∃ M : Structure, Models M T2PlusExtra ∧ Holds M Fin.elim0 BinaryTDec := by
  obtain ⟨P,cl,hg,ht,_hV0,hAmbient⟩ := actual_ious_model_ambient io
  let C : BClosed P.U P.g :=
    closure_from_compile P.U P.g cl (fun _ c => code_compile actual_mul actual_notation c)
  let M := model P.U P.g C
  have hstrict : StrictAgreement P.U P.g C := by
    intro n t p
    exact strict_coord_of_cook P.U P.g C hAmbient t p (cook P.U P.g C hg t p)
  have hax : BaseModel M :=
    noninduction_axioms P.U P.g C (actual_pind P.U P.g cl C)
  refine ⟨M,⟨hax,?_⟩,?_⟩
  · intro f hf
    rcases hf with hf | hf
    · obtain ⟨n,p,hp,rfl⟩ := hf
      exact closeAll_true M _ (true_universal_bounded P.U P.g C hstrict hPH p hp)
    · obtain ⟨n,p,rfl⟩ := hf
      exact closed_bounded_ordinary_source P.U P.g C hstrict hPH p
  · apply binary_bridge_truth (bridge P.U P.g cl C)
    intro n s
    exact typed_to_literal P.U P.g cl hg (actual_terminal_transfer P.U P.g cl hg) ht n s

theorem U3_with_interfaces (io : IOUS V FP H) (cook : StrictCompiler)
    (hPH : BoundedVerifierClosure) :
    ¬ ProvableWith T2PlusExtra (.not BinaryTDec) := by
  obtain ⟨M,hM,hD⟩ := io_T2_model_with_interfaces io cook hPH
  exact actual_nonproof_neg hM hD

theorem I4_with_interfaces (io : IOUS V FP H) (cook : StrictCompiler)
    (hPH : BoundedVerifierClosure) (hne : PneqNP) :
    ¬ ProvableWith T2PlusExtra BinaryTDec ∧
      ¬ ProvableWith T2PlusExtra (.not BinaryTDec) := by
  refine ⟨?_, U3_with_interfaces io cook hPH⟩
  apply actual_nonproof_pos t2Plus_standard
  exact fun hD => hne (binary_standard_iff.mp hD)

#print axioms io_T2_model_with_interfaces
#print axioms U3_with_interfaces
#print axioms I4_with_interfaces
end
end ATG.PaperII.T2NativeAssembly2423
