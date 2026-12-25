import PaperIIPCMEquality
import PaperIIPCMRemainingKernels

/-! Left projection and raw-field equality now have genuine native
implementations, discharging their explicit prior compiler premises.
Other arbitrary clocked composition and concrete PCM kernels remain
named hypotheses, not inferred merely from mathematical computability. -/
namespace ATG.PaperII.PCMRemaining1041
open PCMKernelClosure PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open Set Filter

structure Remaining : Prop where
  runSearch : ∀ r : PCMEnum.Routine, WRep (searchRaw r)
  wordComp : ∀ f g, WRep f → WRep g → WRep (fun x => f (g x))
  boolComp : ∀ f g, BRep f → WRep g → BRep (fun x => f (g x))
  pair : ∀ f g, WRep f → WRep g → WRep (fun x => pairRaw (f x) (g x))
  conjunction : ∀ f g, BRep f → BRep g → BRep (fun x => f x && g x)
  verify : BRep verifyPair
  boolWord : ∀ f, BRep f → WRep (fun x => asBit (f x))
  table : ∀ f, WRep f → WRep (tabulate f)
  permit : ∀ r, BRep (permitKernel r)
  produce : ∀ r, WRep (makeKernel r)

def Remaining.to1040 (K : Remaining) : PCMRemainingKernels.Remaining where
  runSearch := K.runSearch
  leftProjection := PCMLeft.left_rep
  wordComp := K.wordComp
  boolComp := K.boolComp
  pair := K.pair
  conjunction := K.conjunction
  eq := PCMEquality.eq_rep
  verify := K.verify
  boolWord := K.boolWord
  table := K.table
  permit := K.permit
  produce := K.produce

theorem concrete_pcm_lcc_remaining (K : Remaining) (pcm : PCM V FP PS H PC) :
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R :=
  PCMRemainingKernels.concrete_pcm_lcc_remaining K.to1040 pcm

#print axioms Remaining.to1040
#print axioms concrete_pcm_lcc_remaining
end ATG.PaperII.PCMRemaining1041
