import PaperIIPCMRemaining1054
import PaperIIPCMVerifyFull

/-! Actual unrestricted native SAT witness verification is now proved.
Only the literal PCM permission/event and payload production kernels
remain explicit programming/representability hypotheses. This is not a
proof of PCM or of the endpoint arithmetic/model premise. -/
namespace ATG.PaperII.PCMRemaining1055
open PCMKernelClosure PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open Set Filter

structure Remaining : Prop where
  permit : ∀ r, BRep (permitKernel r)
  produce : ∀ r, WRep (makeKernel r)

def Remaining.to1054 (K : Remaining) : PCMRemaining1054.Remaining where
  verify := PCMVerifyFull.verify
  permit := K.permit
  produce := K.produce

theorem concrete_pcm_lcc_remaining (K : Remaining) (pcm : PCM V FP PS H PC) :
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R :=
  PCMRemaining1054.concrete_pcm_lcc_remaining K.to1054 pcm

#print axioms Remaining.to1054
#print axioms concrete_pcm_lcc_remaining
end ATG.PaperII.PCMRemaining1055
