import PaperIIPCMBooleanComp

/-! Actual unrestricted boolComp proved by native finite observer on
the actual singleton word output and the prior genuine composition
compiler. Four concrete kernels still require implementation. -/
namespace ATG.PaperII.PCMRemaining1052
open PCMKernelClosure PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open Set Filter

structure Remaining : Prop where
  verify : BRep verifyPair
  table : ∀ f, WRep f → WRep (tabulate f)
  permit : ∀ r, BRep (permitKernel r)
  produce : ∀ r, WRep (makeKernel r)

def Remaining.to1051 (K : Remaining) : PCMRemaining1051.Remaining where
  boolComp := PCMBooleanComp.boolComp
  verify := K.verify
  table := K.table
  permit := K.permit
  produce := K.produce

theorem concrete_pcm_lcc_remaining (K : Remaining) (pcm : PCM V FP PS H PC) :
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R :=
  PCMRemaining1051.concrete_pcm_lcc_remaining K.to1051 pcm

#print axioms Remaining.to1051
#print axioms concrete_pcm_lcc_remaining
end ATG.PaperII.PCMRemaining1052
