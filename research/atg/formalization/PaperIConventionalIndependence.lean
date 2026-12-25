import PaperIConventionalClass
import PaperIStandardNativeReduction

/-! Precisely locate the still-missing physical machine model translation
in the ordinary P≠NP conditional interpretation of the original theorem.
Unconditional bridge independence was already completed in Cycle1057. -/
namespace PaperI.ConventionalDecode
open PNP.Complexity PNP.Intuitionistic.SATArithmetic
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open PaperI.HardNative PaperI.AdviceTheory PaperI.OrdinaryVerifier ATG.GuardedSubpowerDiagonal
open PaperI.OrdinaryInterpreterTransfer PaperI.StandardClocked

theorem original_lower_conventional_conditional (hT:sourceTransducer) (hS:singleTapeSimulation)
    (hcomplete:NPcomplete MachineComplexity.language) (hne:PneqNP)
    (d : Nat) (hd:2≤d) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    ¬Provable (theory 1 subpowerGuards) (OriginalLower d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (OriginalLower d)) := by
  have hn:¬NativeClockSAT := fun h=>conventional_separation_transfer hT hS hcomplete hne
    (native_polySAT_equiv_clockSAT.mpr h)
  exact original_lower_independent_if_no_native_polySAT d hd n s hn

theorem original_bare_union_conventional_conditional (hT:sourceTransducer) (hS:singleTapeSimulation)
    (hcomplete:NPcomplete MachineComplexity.language) (hne:PneqNP)
    (d : Nat) (hd:2≤d) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    ¬Provable bareProperUnion (OriginalLower d) ∧
    ¬Provable bareProperUnion (.not (OriginalLower d)) := by
  have hn:¬NativeClockSAT := fun h=>conventional_separation_transfer hT hS hcomplete hne
    (native_polySAT_equiv_clockSAT.mpr h)
  exact original_bare_union_lower_independent_if_no_native_polySAT d hd n s hn

#print axioms original_lower_conventional_conditional
#print axioms original_bare_union_conventional_conditional
end PaperI.ConventionalDecode
