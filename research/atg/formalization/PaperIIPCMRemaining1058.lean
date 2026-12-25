import PaperIIPCMRemaining1055Rows
import PaperIITraceTotal
/-! The genuine fixed-code native chronological producer is now discharged.
Only the original literal permit predicate remains among ordinary
native programming kernels. The external PCM hypothesis and model/
theory adequacy obligations remain unchanged. -/
namespace ATG.PaperII.PCMRemaining1058
open PCMKernelClosure PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open Set Filter
def Remaining:Prop:=∀ r,BRep (permitKernel r)

def to1055 (K:Remaining):PCMRemaining1055.Remaining where
  permit:=K
  produce:=TraceTotal.produce

theorem concrete_pcm_lcc_remaining (K:Remaining) (pcm:PCM V FP PS H PC):
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R :=
  PCMRemaining1055.concrete_pcm_lcc_remaining (to1055 K) pcm
#print axioms to1055
#print axioms concrete_pcm_lcc_remaining
end ATG.PaperII.PCMRemaining1058
