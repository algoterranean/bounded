import PaperIISourceRecRemaining
import PaperIISourceRecursionComplete

/-! Actual uniform native compilation of the entire literal CN
intrinsic formation grammar. The previously isolated bounded
recursion compiler premise is now discharged by the physical
generated-input iterative native compiler. No coordinate model
record/controller closure is inferred from bare CN closure. -/
namespace ATG.PaperII.SourceCNComplete
open PaperI.Native
open SourceNativeEnv SourceUniformFormation SourceRecRemaining
open SourceModel SourceMarkerClosure LiteralVPVSourceHull
open ATG.GrammarVPVFormation ATG.GrammarVPVAxiomSchemas

theorem recursion_native : UniformRecursion := by
  intro k arg f h t hf hh
  exact SourceRecursionComplete.recursion_uniform (realizeCode f) (realizeCode h) t hf hh

def nativeKernels : UniformKernels :=kernels recursion_native

theorem cn_closed (U:Large PaperI.Native.Bits) (g:Nat→SourceModel.Routine) (hg:Covers g):
    CNClosed U g :=
  uniform_cn U g hg nativeKernels

#print axioms recursion_native
#print axioms nativeKernels
#print axioms cn_closed
end ATG.PaperII.SourceCNComplete
