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

/-- Same ultrafilter as native LCC. No extra assumption of ambient agreement. -/
theorem source_ambient_agreement (io : IOUS V FP H) (U : Ultrafilter Nat)
    (hu : ∀ K, (sourceLarge U).mem (fun x => K ≤ x.length))
    (L : IndexedLCC (sourceLarge U) (fun i x => value (PCMSourceNormalization.sourceAt i) x)
      (fun j x => value (laneH j) x) canonicalNeg) :
    ∀ F : PaperI.Native.Bits → PaperI.Native.Bits, Represented (sourceLarge U) PCMSourceNormalization.sourceAt F →
      (HullSAT (sourceLarge U) PCMSourceNormalization.sourceAt F ↔
      (sourceLarge U).mem (fun x => ∃ a : PaperI.Native.Bits, rawV (F x) a = true)) := by
  intro F hF
  constructor
  · rintro ⟨a,ha,hv⟩
    exact (sourceLarge U).mono (fun x hx => ⟨a x,hx⟩) hv
  · intro hAmb
    obtain ⟨i,hi⟩ := hF
    have hAmb' : (sourceLarge U).mem (fun x => ∃ a : PaperI.Native.Bits, rawV (value (PCMSourceNormalization.sourceAt i) x) a = true) := (sourceLarge U).mono
      (fun x (hx : (∃ a : PaperI.Native.Bits, rawV (F x) a = true) ∧ F x = value (PCMSourceNormalization.sourceAt i) x) => by
        rw [←hx.2]; exact hx.1) ((sourceLarge U).inter hAmb hi)
    obtain ⟨a,b,hcov⟩ := L.2 i
    simp only [tagV,tagR,tagG,tagH] at hcov
    rcases (sourceLarge U).split hcov with hp | hn
    · refine ⟨value (laneH a),rep_source _ _ (Nat.unpair a).2,?_⟩
      apply (sourceLarge U).mono _ ((sourceLarge U).inter hi hp)
      intro x hx
      rw [hx.1]
      exact hx.2
    · obtain ⟨n,ht⟩ := canonical_tail_unsat io i b
      have htail : (asLarge U).mem (fun m => n < m) := by
        exact (asLarge U).mono (fun m hm => by
          have hh : n+1 ≤ m := by simpa [physical] using hm
          omega) (hu (n+1))
      have hContr : (asLarge U).mem (fun _ => False) := by
        apply (asLarge U).mono _ ((asLarge U).inter htail ((asLarge U).inter hAmb' hn))
        intro m hm
        obtain ⟨hmt,⟨w,hw⟩,hgate⟩ := hm
        apply ht m hmt hgate
        refine ⟨mark w,?_⟩
        rw [canonical_H]
        exact hw
      exact False.elim ((asLarge U).proper hContr)

theorem exists_source_ambient_agreement (io : IOUS V FP H) :
    ∃ U : Ultrafilter Nat, (∀ K, (sourceLarge U).mem (fun x => K ≤ x.length)) ∧
      IndexedLCC (sourceLarge U) (fun i x => value (PCMSourceNormalization.sourceAt i) x)
        (fun j x => value (laneH j) x) canonicalNeg ∧
      (∀ F : PaperI.Native.Bits → PaperI.Native.Bits, Represented (sourceLarge U) PCMSourceNormalization.sourceAt F →
        (HullSAT (sourceLarge U) PCMSourceNormalization.sourceAt F ↔
          (sourceLarge U).mem (fun x => ∃ a : PaperI.Native.Bits, rawV (F x) a = true))) := by
  obtain ⟨U,hu,h⟩ := canonical_lane_lcc (actual_ious_implies_pcm io)
  exact ⟨U,hu,h,source_ambient_agreement io U hu h⟩

#print axioms canonical_tail_unsat
#print axioms source_ambient_agreement
#print axioms exists_source_ambient_agreement
end ATG.PaperII.IOUSNative2421
