import PaperIConventionalSimulation
import PaperIConventionalIndependence

/-! The previous conditional conventional bridge no longer requires a
native-to-single-tape simulation premise. All physical initialization
and simulation is checked. The remaining actual source translation
machine is explicitly retained, as is the already-known frozen SAT
NP-completeness theorem (not rebuilt in this closure). -/
namespace PaperI.ConventionalInit
open PNP.Complexity PNP.Intuitionistic.SATArithmetic
open PaperI.ConventionalDecode PaperI.RawSearchDecisionCompiler
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open PaperI.HardNative PaperI.AdviceTheory PaperI.OrdinaryVerifier ATG.GuardedSubpowerDiagonal
open PaperI.OrdinaryInterpreterTransfer PaperI.StandardClocked

theorem conventional_separation_of_source (hT:sourceTransducer)
    (hcomplete:NPcomplete MachineComplexity.language) (hne:PneqNP) : ¬NativePolySAT :=
  conventional_separation_transfer hT single_tape_simulation_exact hcomplete hne

theorem original_lower_conventional_of_source (hT:sourceTransducer)
    (hcomplete:NPcomplete MachineComplexity.language) (hne:PneqNP)
    (d : Nat) (hd:2≤d) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    ¬Provable (theory 1 subpowerGuards) (OriginalLower d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (OriginalLower d)) :=
  original_lower_conventional_conditional hT single_tape_simulation_exact hcomplete hne d hd n s

theorem original_bare_union_conventional_of_source (hT:sourceTransducer)
    (hcomplete:NPcomplete MachineComplexity.language) (hne:PneqNP)
    (d : Nat) (hd:2≤d) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    ¬Provable bareProperUnion (OriginalLower d) ∧
    ¬Provable bareProperUnion (.not (OriginalLower d)) :=
  original_bare_union_conventional_conditional hT single_tape_simulation_exact hcomplete hne d hd n s

#print axioms conventional_separation_of_source
#print axioms original_lower_conventional_of_source
#print axioms original_bare_union_conventional_of_source
end PaperI.ConventionalInit
