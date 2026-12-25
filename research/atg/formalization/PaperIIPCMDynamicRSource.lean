import PaperIIPCMDynamicRFull
import PaperIISourceNativeClosure

/-! One fixed genuinely polynomially stopped Boolean-output source
for the entire literal dynamic PCM checker. This existential choice
is a *single standard finite native table*, not an arbitrary
variable-index selector. Any controller generator can use it as
one literal fixed program. -/
namespace ATG.PaperII.PCMDynamicRSource
open PaperI.Native PCMKernelClosure SourceModel SourceNativeClosure
open PCMDynamicRFull PCMDynamicPayloadFields

theorem lane_source :
    ∃ R:SourceModel.Routine,∀ w,SourceModel.value R w=[gate w] :=
  wrep_has_routine _ (PCMNativeComplete.nativeKernels.boolWord gate gate_rep)

theorem original_source :
    ∃ R:SourceModel.Routine,∀ w,SourceModel.value R w=[originalGate w] :=
  wrep_has_routine _ (PCMNativeComplete.nativeKernels.boolWord originalGate originalGate_rep)

/-- The same literal source program computes every ordinal query. -/
theorem lane_source_exact :
    ∃ R:SourceModel.Routine,∀ r m F w,SourceModel.value R (input r m F w)=[PCMFixedLane.RLane r m F w] := by
  obtain ⟨R,hR⟩:=lane_source
  exact ⟨R,fun r m F w=>by rw [hR,gate_exact]⟩

/-- The same literal source program computes every unindexed original
query, with the ordinal extracted from the original supplied payload. -/
theorem original_source_exact :
    ∃ R:SourceModel.Routine,∀ m F w,SourceModel.value R (PCMCanonicalLane.laneInput m F w)=[PCMExecutable.R m F w] := by
  obtain ⟨R,hR⟩:=original_source
  exact ⟨R,fun m F w=>by rw [hR,originalGate_exact]⟩

#print axioms lane_source
#print axioms original_source
#print axioms lane_source_exact
#print axioms original_source_exact
end ATG.PaperII.PCMDynamicRSource
