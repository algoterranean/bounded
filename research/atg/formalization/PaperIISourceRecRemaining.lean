import PaperIISourceUniformFormation
import PaperIISourceNativeBoundedOps

/-! All uniform native CN formation cases other than bounded recursion
are supplied by independently verified actual native compilers.
The only remaining CN kernel premise is a compiler for the genuine
bounded recursion syntax, with actual input/output realization. -/
namespace ATG.PaperII.SourceRecRemaining
open PaperI.Native PCMKernelClosure
open SourceNativeEnv SourceUniformMatrix SourceUniformFormation
open SourceModel SourceMarkerClosure SaturatedSourceHull LiteralVPVSourceHull
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVBase
open ATG.GrammarVPVSchemes ATG.GrammarVPVLanguage ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVTextbookTheory ATG.GrammarVPVTextbookLK2
open ATG.PaperII.LiteralNativeSentence ATG.PaperII.StandardNativeDecision
open ATG.PaperII.LiteralStandardSeparation ATG.PaperII.SourceReducedClosure
abbrev Bits := PaperI.Native.Bits

def UniformRecursion : Prop :=
  ∀ {k} {arg:Fin k→Ty} (f:Code k arg .str)
    (h:Code (k+2) (StepCtx arg) .str) (t:Base (prepend arg)),
      UniformOp (realizeCode f)→UniformOp (realizeCode h)→UniformOp (realizeCode (.recursion f h t))

def kernels (hr:UniformRecursion) : UniformKernels :=
  ⟨SourceNativeArithmetic.zero_uniform,SourceNativeArithmetic.one_uniform,SourceNativeArithmetic.plus_uniform,
   SourceNativeArithmetic.times_uniform,SourceNativeArithmetic.len_uniform,SourceNativeArithmetic.pred_uniform,
   SourceNativeBoundedOps.fse_uniform,SourceNativeArithmetic.le_uniform,SourceNativeBoundedOps.bit_uniform,
   (fun p t hp=>SourceNativeBoundedOps.comprehension_uniform (realizeMatrix p) t hp),
   (fun p t hp=>SourceNativeBoundedOps.minimum_uniform (realizeMatrix p) t hp),hr⟩

theorem cn_of_recursion (U : Large Bits) (g : Nat→SourceModel.Routine) (hg:Covers g)
    (hr:UniformRecursion) : CNClosed U g :=
  uniform_cn U g hg (kernels hr)

theorem literal_of_recursion (P:Problem) (hg:Covers P.g) (hh:Covers P.h)
    (hr:UniformRecursion) (R:RemainingRecords P) (hn:¬NativeClockedSAT) :
    ¬Provable LiteralVPV (literalTotal ATG.PaperII.FormedVerifierName.nativeNames) ∧
    ¬Provable LiteralVPV (.neg (literalTotal ATG.PaperII.FormedVerifierName.nativeNames)) :=
  literal_two_sided _ P (recordClosure P hg hh R) (marker_closed P.U P.g hg)
    (cn_of_recursion P.U P.g hg hr) hn

#print axioms kernels
#print axioms cn_of_recursion
#print axioms literal_of_recursion
end ATG.PaperII.SourceRecRemaining
