import PaperIIPCMIOUSActual1068
import PaperIIPCMCanonicalLaneSource
import PaperIISaturatedSourceHull
import PaperIIPCMCanonicalLaneLCC

set_option maxHeartbeats 1200000
namespace ATG.PaperII.IOUSNative2421
open PaperI.Native PCMClosure PCMClockedChecker PCMClocked PCMEnum
open PCMFinite PCMFiniteModel PCMNumericTrace PCMLiteralLearner PCMKernelClosure PCMFixedLaneModel
open PCMIOUSMask1068 PCMIOUSActual1068
open PCMCanonicalLaneLCC PCMCanonicalLaneSource PCMSourceNormalization PCMSourceCoverage
open PCMLCCSourceBridge PCMIndexedPrefix DynamicLCC
open SourceModel SaturatedSourceHull Set Filter

/-- Actual fixed standard negative gate, with the exact archived mask and
    global eventual soundness (not an assumption of actual UNSAT). -/
theorem canonical_tail_unsat (io : IOUS V FP H) (i j : Nat) :
    ∃ n, ∀ m, n < m →
      canonicalNeg j (physical m) (value (PCMSourceNormalization.sourceAt i) (physical m))
        (value (laneH j) (physical m)) = true →
      ¬ ∃ a : Word, V (H (clockedIndex (PCMSourceNormalization.sourceAt i)) m) a = true := by
  classical
  let F := clockedIndex (PCMSourceNormalization.sourceAt i)
  let G := canonicalNeg j
  obtain ⟨s, hs⟩ := nativePred_rep (Nat.unpair j).1 (PCMSourceNormalization.sourceAt i) (laneH j)
  let masked := fun m => mark (maskRaw s (routineAt F) (physical m))
  have hf : FP masked := mask_FP s (routineAt F)
  have mask : ∀ m a, V (masked m) a = true ↔
      G (physical m) (value (PCMSourceNormalization.sourceAt i) (physical m)) (value (laneH j) (physical m)) = true ∧
      V (H F m) a = true := by
    intro m a
    change V (mark (maskRaw s (routineAt F) (List.replicate m true))) a = true ↔ _
    have hh := hs (physical m)
    change decisionValue s (PCMBatch.unaryInput m) =
      G (physical m) (value (PCMSourceNormalization.sourceAt i) (physical m)) (value (laneH j) (physical m)) at hh
    rw [masked_H, hh]
  by_cases ht : ∃ n, ∀ m, n < m →
      canonicalNeg j (physical m) (value (PCMSourceNormalization.sourceAt i) (physical m))
        (value (laneH j) (physical m)) = true →
      ¬ ∃ a : Word, V (H F m) a = true
  · exact ht
  · exfalso
    have hinf : InfiniteOn (fun m => ∃ w, V (masked m) w = true) := by
      intro n
      by_contra hn
      apply ht
      refine ⟨n, ?_⟩
      intro m hm hgate hw
      obtain ⟨w, hw⟩ := hw
      exact hn ⟨m,hm,w,(mask m w).mpr ⟨hgate,hw⟩⟩
    obtain ⟨k,hk⟩ := io masked hf hinf
    obtain ⟨n,hn⟩ := uniform_eventual_compatibility actualEvents S V H Q PCMExecutable.R
      (fun _ _ _ => Iff.rfl) PCMExecutable.R_sound k
    obtain ⟨m,hm,hacc⟩ := hk n
    obtain ⟨hg,hv⟩ := (mask m (H k m)).mp hacc
    have hR := canonical_neg_sound _ _ _ _ hg
    change PCMExecutable.R (physical m).length (mark (value (PCMSourceNormalization.sourceAt i) (physical m)))
      (mark (value (laneH j) (physical m))) = true at hR
    rw [←canonical_H, show (physical m).length = m by simp [physical]] at hR
    exact hn m hm (H F m) (mark (value (laneH j) (physical m))) ⟨hv,hR⟩


#print axioms canonical_tail_unsat
end ATG.PaperII.IOUSNative2421
