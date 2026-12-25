import PaperIIPCMMarker
import PaperIIPCMStrip
import PaperIIPCMRight

/-! Remove four already verified native search kernels from the
previous explicit contract. The remaining compiler assumptions are
still named exactly, particularly clock-preserving composition,
fixed synthesis and supplied-bit permit execution. -/
namespace ATG.PaperII.PCMRemainingKernels
open PCMKernelClosure PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open Set Filter

structure Remaining : Prop where
  runSearch : ∀ r : PCMEnum.Routine, WRep (searchRaw r)
  leftProjection : WRep left
  wordComp : ∀ f g, WRep f → WRep g → WRep (fun x => f (g x))
  boolComp : ∀ f g, BRep f → WRep g → BRep (fun x => f (g x))
  pair : ∀ f g, WRep f → WRep g → WRep (fun x => pairRaw (f x) (g x))
  conjunction : ∀ f g, BRep f → BRep g → BRep (fun x => f x && g x)
  eq : BRep eqPair
  verify : BRep verifyPair
  boolWord : ∀ f, BRep f → WRep (fun x => asBit (f x))
  table : ∀ f, WRep f → WRep (tabulate f)
  permit : ∀ r, BRep (permitKernel r)
  produce : ∀ r, WRep (makeKernel r)

def Remaining.toKernels (K : Remaining) : Kernels where
  runSearch := K.runSearch
  identity := PCMIdentity.identity_rep
  marker := PCMMarker.marker_rep
  stripMarker := PCMStrip.strip_rep
  leftProjection := K.leftProjection
  rightProjection := PCMRight.right_rep
  wordComp := K.wordComp
  boolComp := K.boolComp
  pair := K.pair
  conjunction := K.conjunction
  eq := K.eq
  verify := K.verify
  boolWord := K.boolWord
  table := K.table
  permit := K.permit
  produce := K.produce

theorem concrete_pcm_lcc_remaining (K : Remaining) (pcm : PCM V FP PS H PC) :
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R :=
  concrete_pcm_lcc_kernel K.toKernels pcm

#print axioms Remaining.toKernels
#print axioms concrete_pcm_lcc_remaining
end ATG.PaperII.PCMRemainingKernels
