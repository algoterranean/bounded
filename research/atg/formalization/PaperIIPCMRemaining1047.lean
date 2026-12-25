import PaperIIPCMRemaining1041
import PaperIIPCMBoolWordFull

/-! The unrestricted native Boolean-to-marked-word kernel is now
proved. The nine remaining ordinary programming/resource kernels
are explicit hypotheses. No additional PCM or model claim. -/
namespace ATG.PaperII.PCMRemaining1047
open PCMKernelClosure PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open Set Filter

structure Remaining : Prop where
  runSearch : ∀ r : PCMEnum.Routine, WRep (searchRaw r)
  wordComp : ∀ f g, WRep f → WRep g → WRep (fun x => f (g x))
  boolComp : ∀ f g, BRep f → WRep g → BRep (fun x => f (g x))
  pair : ∀ f g, WRep f → WRep g → WRep (fun x => pairRaw (f x) (g x))
  conjunction : ∀ f g, BRep f → BRep g → BRep (fun x => f x && g x)
  verify : BRep verifyPair
  table : ∀ f, WRep f → WRep (tabulate f)
  permit : ∀ r, BRep (permitKernel r)
  produce : ∀ r, WRep (makeKernel r)

def Remaining.to1041 (K : Remaining) : PCMRemaining1041.Remaining where
  runSearch := K.runSearch
  wordComp := K.wordComp
  boolComp := K.boolComp
  pair := K.pair
  conjunction := K.conjunction
  verify := K.verify
  boolWord := PCMBoolWordFull.boolWord
  table := K.table
  permit := K.permit
  produce := K.produce

theorem concrete_pcm_lcc_remaining (K : Remaining) (pcm : PCM V FP PS H PC) :
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R :=
  PCMRemaining1041.concrete_pcm_lcc_remaining K.to1041 pcm

#print axioms Remaining.to1041
#print axioms concrete_pcm_lcc_remaining
end ATG.PaperII.PCMRemaining1047
