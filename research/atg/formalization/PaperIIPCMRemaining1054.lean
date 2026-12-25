import PaperIIPCMRemaining1052
import PaperIIPCMTablesNativeFull
/-! Actual unrestricted native table kernel now proved. The literal
negative checker and model construction are still conditional on
three exact concrete native programming obligations. -/
namespace ATG.PaperII.PCMRemaining1054
open PCMKernelClosure PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open Set Filter
structure Remaining : Prop where
  verify : BRep verifyPair
  permit : ∀ r, BRep (permitKernel r)
  produce : ∀ r, WRep (makeKernel r)
def Remaining.to1052 (K:Remaining):PCMRemaining1052.Remaining where
  verify:=K.verify
  table:=PCMTablesNativeFull.table
  permit:=K.permit
  produce:=K.produce
theorem concrete_pcm_lcc_remaining (K:Remaining) (pcm:PCM V FP PS H PC):
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R :=
  PCMRemaining1052.concrete_pcm_lcc_remaining K.to1052 pcm
#print axioms Remaining.to1052
#print axioms concrete_pcm_lcc_remaining
end ATG.PaperII.PCMRemaining1054
