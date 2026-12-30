import PaperIIPCMLiteralLanes1066
import PaperIIPCMCanonicalLaneLCC

set_option maxHeartbeats 1200000
namespace ATG.PaperII.IOUSNative2421
open PaperI.Native PCMClosure PCMClockedChecker PCMClocked PCMEnum
open PCMFinite PCMFiniteModel PCMNumericTrace PCMLiteralLearner PCMKernelClosure
open PCMCanonicalLaneLCC PCMSourceNormalization PCMSourceCoverage
open PCMLCCSourceBridge PCMIndexedPrefix DynamicLCC
open SourceModel SaturatedSourceHull Set Filter
open PCMLiteralLanes1066 PCMFixedLaneSource PCMFixedLaneModel
/-- Preserve the very same ultrafilter when replacing strict producer-only
    gates by the literal physical certificate checker used by the controller. -/
theorem literal_of_canonical (U : Ultrafilter Nat)
    (hu : ∀ K, (sourceLarge U).mem (fun x => K ≤ x.length))
    (L : IndexedLCC (sourceLarge U) (fun i x => value (PCMSourceNormalization.sourceAt i) x)
      (fun j x => value (laneH j) x) canonicalNeg) :
    IndexedLCC (sourceLarge U) (fun i x => value (PCMSourceNormalization.sourceAt i) x)
      (fun j x => value (laneH j) x) literalNeg := by
  simp only [IndexedLCC,LCC,Compatible,Coverage,tagV,tagR,tagG,tagH] at L ⊢
  refine ⟨?_,?_⟩
  · intro i j l
    obtain ⟨n,hn⟩ := uniform_eventual_compatibility actualEvents S V H Q PCMExecutable.R
      (fun _ _ _ => Iff.rfl) PCMExecutable.R_sound (clockedIndex (laneH j))
    apply (asLarge U).mono _ (hu (n+1))
    intro m hm hh
    have hnm : n < m := by
      have hlen : n+1 ≤ m := by simpa [physical] using hm
      omega
    have hp : V (H (clockedIndex (PCMSourceNormalization.sourceAt i)) m) (H (clockedIndex (laneH j)) m) = true := by
      rw [canonical_H,clockedIndex_H]
      exact hh.1
    have hR := source_lane_sound _ _ _ _ hh.2
    change PCMExecutable.R (physical m).length (mark (value (PCMSourceNormalization.sourceAt i) (physical m)))
      (mark (value (laneH l) (physical m))) = true at hR
    rw [←canonical_H, show (physical m).length = m by simp [physical]] at hR
    exact hn m hnm _ _ ⟨hp,hR⟩
  · intro i
    obtain ⟨a,b,h⟩ := L.2 i
    refine ⟨a,b,(sourceLarge U).mono ?_ h⟩
    intro x hx
    rcases hx with hp|hn
    · exact Or.inl hp
    · exact Or.inr (PCMCanonicalLane.canonical_sound _ _ _ _ hn)

#print axioms literal_of_canonical
end ATG.PaperII.IOUSNative2421
