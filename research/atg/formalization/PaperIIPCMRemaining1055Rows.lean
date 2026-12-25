import PaperIIPCMRemaining1055
import PaperIIProducerTraceLayout
/-! Sharper sufficient concrete programming interface: ordinary native
permit kernel and fixed literal full chronological row-stream emitter.
The source-code family may have arbitrary fixed descriptors, not a
uniform variable exponent. This interface suffices for original
Remaining1055; equivalence with its producer hypothesis is not claimed. -/
namespace ATG.PaperII.PCMRemaining1055Rows
open PCMKernelClosure PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open Set Filter
structure Remaining : Prop where
  permit:∀ r,BRep (permitKernel r)
  rows:ProducerTraceLayout.FixedRows
def Remaining.to1055 (K:Remaining):PCMRemaining1055.Remaining where
  permit:=K.permit
  produce:=ProducerTraceLayout.producer_from_rows K.rows
theorem concrete_pcm_lcc_remaining (K:Remaining) (pcm:PCM V FP PS H PC):
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R :=
  PCMRemaining1055.concrete_pcm_lcc_remaining K.to1055 pcm
#print axioms Remaining.to1055
#print axioms concrete_pcm_lcc_remaining
end ATG.PaperII.PCMRemaining1055Rows
