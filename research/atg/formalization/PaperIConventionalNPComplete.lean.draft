import PaperIConventionalSourceConsequences
import PNP.Intuitionistic.TotalSATReduction

/-! Final conventional conditional separation: the original repository's
actual SAT NP-completeness theorem is imported and applied with exact
native source compiler + single-tape simulation. No physical source,
clock, or NP-completeness premise remains beyond conventional PneqNP.
This file is a draft until its full exact original dependency closure
has successfully replayed. -/
namespace PaperI.ConventionalSourceMachine
open PNP.Strings PNP.Problems PNP.Intuitionistic.SATArithmetic PNP.Complexity
open ATG.PaperII PaperI.Native PaperI.ConventionalDecode PaperI.RawSearchDecisionCompiler
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open PaperI.HardNative PaperI.AdviceTheory PaperI.OrdinaryVerifier ATG.GuardedSubpowerDiagonal
open PaperI.OrdinaryInterpreterTransfer PaperI.StandardClocked

theorem conventional_PneqNP_implies_native_clock_separation
    (hne:PneqNP) : ¬NativeClockSAT :=
  conventional_clockSAT_separation TotalSATReduction.SAT_NPcomplete hne

theorem conventional_PneqNP_implies_standard_Theta
    (hne:PneqNP) (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    Holds stdCanonical n s Theta :=
  conventional_theta_standard_true TotalSATReduction.SAT_NPcomplete hne n s

theorem original_lower_independent_conventional_PneqNP
    (hne:PneqNP) (d:Nat) (hd:2≤d) (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    ¬Provable (theory 1 subpowerGuards) (OriginalLower d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (OriginalLower d)) :=
  conventional_original_lower TotalSATReduction.SAT_NPcomplete hne d hd n s

theorem original_bare_union_independent_conventional_PneqNP
    (hne:PneqNP) (d:Nat) (hd:2≤d) (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    ¬Provable bareProperUnion (OriginalLower d) ∧
    ¬Provable bareProperUnion (.not (OriginalLower d)) :=
  conventional_original_bare_union TotalSATReduction.SAT_NPcomplete hne d hd n s

theorem original_bare_stage_independent_conventional_PneqNP
    (hne:PneqNP) (d a b:Nat) (hd:2≤d) (ha:0<a) (hab:a<b)
    (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (OriginalLower d) ∧
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (.not (OriginalLower d)) :=
  conventional_original_bare_stage TotalSATReduction.SAT_NPcomplete hne d a b hd ha hab n s

#print axioms PNP.Intuitionistic.SATArithmetic.TotalSATReduction.SAT_NPcomplete
#print axioms conventional_PneqNP_implies_native_clock_separation
#print axioms conventional_PneqNP_implies_standard_Theta
#print axioms original_lower_independent_conventional_PneqNP
#print axioms original_bare_union_independent_conventional_PneqNP
#print axioms original_bare_stage_independent_conventional_PneqNP
end PaperI.ConventionalSourceMachine
