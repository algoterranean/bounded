import PaperIConventionalSourceTotal
import PaperIConventionalSourceBridge

namespace PaperI.ConventionalSourceMachine
open PNP.Strings PNP.Problems PNP.Intuitionistic.SATArithmetic PNP.Complexity
open ATG.PaperII PaperI.Native PaperI.ConventionalDecode PaperI.RawSearchDecisionCompiler
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open PaperI.HardNative PaperI.AdviceTheory PaperI.OrdinaryVerifier ATG.GuardedSubpowerDiagonal
open PaperI.OrdinaryInterpreterTransfer PaperI.StandardClocked

theorem conventional_original_lower (hcomplete:NPcomplete MachineComplexity.language) (hne:PneqNP)
    (d:Nat) (hd:2≤d) (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    ¬Provable (theory 1 subpowerGuards) (OriginalLower d) ∧
    ¬Provable (theory 1 subpowerGuards) (.not (OriginalLower d)) :=
  native_stream_original_lower sourceStream source_stream_total
    (fun w=>(source_stream_properties w).2.1) (fun w=>(source_stream_properties w).2.2) hcomplete hne d hd n s

#print axioms conventional_original_lower
end PaperI.ConventionalSourceMachine
