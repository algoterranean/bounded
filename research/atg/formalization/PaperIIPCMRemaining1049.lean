import PaperIIPCMRunSearchFull

/-! The unrestricted actual runSearch kernel is now proved. Seven
ordinary programming/resource kernels remain named hypotheses.
No extra PCM or arithmetic model claim. -/
namespace ATG.PaperII.PCMRemaining1049
open PCMKernelClosure PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open Set Filter

structure Remaining : Prop where
  wordComp : ∀ f g, WRep f → WRep g → WRep (fun x => f (g x))
  boolComp : ∀ f g, BRep f → WRep g → BRep (fun x => f (g x))
  pair : ∀ f g, WRep f → WRep g → WRep (fun x => pairRaw (f x) (g x))
  verify : BRep verifyPair
  table : ∀ f, WRep f → WRep (tabulate f)
  permit : ∀ r, BRep (permitKernel r)
  produce : ∀ r, WRep (makeKernel r)

def Remaining.to1048 (K : Remaining) : PCMRemaining1048.Remaining where
  runSearch := PCMRunSearchFull.runSearch
  wordComp := K.wordComp
  boolComp := K.boolComp
  pair := K.pair
  verify := K.verify
  table := K.table
  permit := K.permit
  produce := K.produce

theorem concrete_pcm_lcc_remaining (K : Remaining) (pcm : PCM V FP PS H PC) :
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R :=
  PCMRemaining1048.concrete_pcm_lcc_remaining K.to1048 pcm

#print axioms Remaining.to1048
#print axioms concrete_pcm_lcc_remaining
end ATG.PaperII.PCMRemaining1049
