import PaperIIPCMWordCompFull

/-! Actual unrestricted wordComp proved. Five ordinary
programming/resource kernels remain explicit hypotheses. -/
namespace ATG.PaperII.PCMRemaining1051
open PCMKernelClosure PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open Set Filter

structure Remaining : Prop where
  boolComp : ∀ f g, BRep f → WRep g → BRep (fun x => f (g x))
  verify : BRep verifyPair
  table : ∀ f, WRep f → WRep (tabulate f)
  permit : ∀ r, BRep (permitKernel r)
  produce : ∀ r, WRep (makeKernel r)

def Remaining.to1050 (K : Remaining) : PCMRemaining1050.Remaining where
  wordComp := PCMWordCompFull.wordComp
  boolComp := K.boolComp
  verify := K.verify
  table := K.table
  permit := K.permit
  produce := K.produce

theorem concrete_pcm_lcc_remaining (K : Remaining) (pcm : PCM V FP PS H PC) :
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R :=
  PCMRemaining1050.concrete_pcm_lcc_remaining K.to1050 pcm

#print axioms Remaining.to1050
#print axioms concrete_pcm_lcc_remaining
end ATG.PaperII.PCMRemaining1051
