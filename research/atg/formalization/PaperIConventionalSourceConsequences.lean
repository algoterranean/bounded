import PaperIConventionalSourceEndpoint

/-! Standard conventional consequence of the actual native source compiler
and fresh-input single-tape simulation. No compiler or physical runtime
premise remains. The original source NP-completeness theorem is still an
explicit proposition until its exact dependency closure is rebuilt. -/
namespace PaperI.ConventionalSourceMachine
open PNP.Strings PNP.Problems PNP.Intuitionistic.SATArithmetic PNP.Complexity
open ATG.PaperII PaperI.Native PaperI.ConventionalDecode PaperI.RawSearchDecisionCompiler
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0 ATG.CanonicalStrings
open PaperI.HardNative PaperI.AdviceTheory PaperI.OrdinaryVerifier ATG.GuardedSubpowerDiagonal
open PaperI.OrdinaryInterpreterTransfer PaperI.StandardClocked

theorem conventional_nativeSAT_separation (hcomplete:NPcomplete MachineComplexity.language)
    (hne:PneqNP) : ¬NativePolySAT :=
  native_stream_separation sourceStream source_stream_total
    (fun w=>(source_stream_properties w).2.1)
    (fun w=>(source_stream_properties w).2.2) hcomplete hne

theorem conventional_clockSAT_separation (hcomplete:NPcomplete MachineComplexity.language)
    (hne:PneqNP) : ¬NativeClockSAT :=
  fun h=>conventional_nativeSAT_separation hcomplete hne (native_polySAT_equiv_clockSAT.mpr h)

theorem conventional_theta_standard_true (hcomplete:NPcomplete MachineComplexity.language)
    (hne:PneqNP) (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    Holds stdCanonical n s Theta :=
  (standard_theta_exact n s).mpr (conventional_clockSAT_separation hcomplete hne)

theorem conventional_original_bare_union (hcomplete:NPcomplete MachineComplexity.language)
    (hne:PneqNP) (d:Nat) (hd:2≤d) (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    ¬Provable bareProperUnion (OriginalLower d) ∧
    ¬Provable bareProperUnion (.not (OriginalLower d)) :=
  original_bare_union_lower_independent_if_no_native_polySAT d hd n s
    (conventional_clockSAT_separation hcomplete hne)

theorem conventional_original_bare_stage (hcomplete:NPcomplete MachineComplexity.language)
    (hne:PneqNP) (d a b:Nat) (hd:2≤d) (ha:0<a) (hab:a<b)
    (n:NEnv stdCanonical) (s:SEnv stdCanonical) :
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (OriginalLower d) ∧
    ¬Provable (ATGPaperIIIInterpreterSchedule.interpreterStage a b) (.not (OriginalLower d)) :=
  original_bare_stage_lower_independent_if_no_native_polySAT d a b hd ha hab n s
    (conventional_clockSAT_separation hcomplete hne)

#print axioms conventional_nativeSAT_separation
#print axioms conventional_clockSAT_separation
#print axioms conventional_theta_standard_true
#print axioms conventional_original_bare_union
#print axioms conventional_original_bare_stage
end PaperI.ConventionalSourceMachine
