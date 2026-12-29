import PaperIIPCMIOUSActual1068
import PaperIIPCMCanonicalLaneSource
import PaperIIActualPCMModel1070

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
      canonicalNeg j (physical m) (value (sourceAt i) (physical m))
        (value (laneH j) (physical m)) = true →
      ¬ ∃ a : Word, V (H (clockedIndex (sourceAt i)) m) a = true := by
  classical
  let F := clockedIndex (sourceAt i)
  let G := canonicalNeg j
  obtain ⟨s, hs⟩ := nativePred_rep (Nat.unpair j).1 (sourceAt i) (laneH j)
  let masked := fun m => mark (maskRaw s (routineAt F) (physical m))
  have hf : FP masked := mask_FP s (routineAt F)
  have mask : ∀ m a, V (masked m) a = true ↔
      G (physical m) (value (sourceAt i) (physical m)) (value (laneH j) (physical m)) = true ∧
      V (H F m) a = true := by
    intro m a
    change V (mark (maskRaw s (routineAt F) (List.replicate m true))) a = true ↔ _
    have hh := hs (physical m)
    change decisionValue s (PCMBatch.unaryInput m) =
      G (physical m) (value (sourceAt i) (physical m)) (value (laneH j) (physical m)) at hh
    rw [masked_H, hh]
  by_cases ht : ∃ n, ∀ m, n < m →
      canonicalNeg j (physical m) (value (sourceAt i) (physical m))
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
    change PCMExecutable.R (physical m).length (mark (value (sourceAt i) (physical m)))
      (mark (value (laneH j) (physical m))) = true at hR
    rw [←canonical_H, show (physical m).length = m by simp [physical]] at hR
    exact hn m hm (H F m) (mark (value (laneH j) (physical m))) ⟨hv,hR⟩

/-- Same ultrafilter as native LCC. No extra assumption of ambient agreement. -/
theorem source_ambient_agreement (io : IOUS V FP H) (U : Ultrafilter Nat)
    (hu : ∀ K, (sourceLarge U).mem (fun x => K ≤ x.length))
    (L : IndexedLCC (sourceLarge U) (fun i x => value (sourceAt i) x)
      (fun j x => value (laneH j) x) canonicalNeg) :
    ∀ F : Bits → Bits, Represented (sourceLarge U) sourceAt F →
      HullSAT (sourceLarge U) sourceAt F ↔
      (sourceLarge U).mem (fun x => ∃ a : Bits, rawV (F x) a = true) := by
  intro F hF
  constructor
  · rintro ⟨a,ha,hv⟩
    exact (sourceLarge U).mono (fun x hx => ⟨a x,hx⟩) hv
  · intro hAmb
    obtain ⟨i,hi⟩ := hF
    have hAmb' : (sourceLarge U).mem (fun x => ∃ a : Bits, rawV (value (sourceAt i) x) a = true) := (sourceLarge U).mono
      (fun x (hx : (∃ a : Bits, rawV (F x) a = true) ∧ F x = value (sourceAt i) x) => by
        rw [←hx.2]; exact hx.1) ((sourceLarge U).inter hAmb hi)
    obtain ⟨a,b,hcov⟩ := L.2 i
    change (sourceLarge U).mem (fun x =>
      rawV (value (sourceAt i) x) (value (laneH a) x) = true ∨
      canonicalNeg b x (value (sourceAt i) x) (value (laneH b) x) = true) at hcov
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
      IndexedLCC (sourceLarge U) (fun i x => value (sourceAt i) x)
        (fun j x => value (laneH j) x) canonicalNeg ∧
      (∀ F : Bits → Bits, Represented (sourceLarge U) sourceAt F →
        (HullSAT (sourceLarge U) sourceAt F ↔
          (sourceLarge U).mem (fun x => ∃ a : Bits, rawV (F x) a = true))) := by
  obtain ⟨U,hu,h⟩ := canonical_lane_lcc (actual_ious_implies_pcm io)
  exact ⟨U,hu,h,source_ambient_agreement io U hu h⟩

#print axioms canonical_tail_unsat
#print axioms source_ambient_agreement
#print axioms exists_source_ambient_agreement
open PCMLiteralLanes1066 PCMFixedLaneSource PCMCanonicalLaneProblem
open PCMControllerCandidate1066
open PCMIndexedHull DynamicConfigIndexFull
open SourceRecRemaining SourceMarkerClosure SourceNativeClosure PCMFairScan1065
open PCMFairController1065 (CofinalRank rank_fair)
open LiteralVPVSourceHull TypedNativeTotal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open SourceOldBinding1069 SourceV0Comprehension1070
open ControllerWordOps ControllerSourceAtFinish
noncomputable section

/-- Preserve the very same ultrafilter when replacing strict producer-only
    gates by the literal physical certificate checker used by the controller. -/
theorem literal_of_canonical (U : Ultrafilter Nat)
    (hu : ∀ K, (sourceLarge U).mem (fun x => K ≤ x.length))
    (L : IndexedLCC (sourceLarge U) (fun i x => value (sourceAt i) x)
      (fun j x => value (laneH j) x) canonicalNeg) :
    IndexedLCC (sourceLarge U) (fun i x => value (sourceAt i) x)
      (fun j x => value (laneH j) x) literalNeg := by
  refine ⟨?_,?_⟩
  · intro i j l
    obtain ⟨n,hn⟩ := uniform_eventual_compatibility actualEvents S V H Q PCMExecutable.R
      (fun _ _ _ => Iff.rfl) PCMExecutable.R_sound (clockedIndex (laneH j))
    apply (asLarge U).mono _ (hu (n+1))
    intro m hm hh
    have hnm : n < m := by
      have hlen : n+1 ≤ m := by simpa [physical] using hm
      omega
    have hp : V (H (clockedIndex (sourceAt i)) m) (H (clockedIndex (laneH j)) m) = true := by
      rw [canonical_H,clockedIndex_H]
      exact hh.1
    have hR := source_lane_sound _ _ _ _ hh.2
    change PCMExecutable.R (physical m).length (mark (value (sourceAt i) (physical m)))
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

/-- The very same controller model witnesses both TypedTotal and exact
    ambient-vs-hull SAT agreement, retaining the old V0 axiom proof. -/
theorem candidate_model_ambient (io : IOUS V FP H) (N : LiteralLanes) (C : Candidate N) :
    ∃ (P : IndexedProblem)(cl : CNClosed P.U P.g),
      Covers P.g ∧ TypedTotal P.U P.g ∧ Satisfies (oldModel P.U P.g cl) V0.Axiom ∧
      (∀ F : Bits → Bits, Represented P.U P.g F →
        (HullSAT P.U P.g F ↔ P.U.mem (fun x => ∃ a : Bits, rawV (F x) a = true))) := by
  obtain ⟨R,hR⟩ := wrep_has_routine _ (selected_rep N C)
  obtain ⟨U,hu,L,hAmb⟩ := exists_source_ambient_agreement io
  let P := fairProblem U hu (literal_of_canonical U hu L) N (rank C.ready) (rank_cofinal _ C.eventual)
  have hc := controller_rep U N (rank C.ready) R (fun m => (hR _).trans (selected_exact N C m))
  have cc : CanonicalClosure P := canonicalClosure_of_code P sourceCovers laneH_covers hc
  let cl := cn_of_recursion P.U P.g sourceCovers SourceCNComplete.recursion_native
  refine ⟨P,cl,sourceCovers,?_,old_satisfies_V0 P.U P.g cl,hAmb⟩
  exact PCMIndexedHull.typed_source_total P cc (marker_closed P.U P.g sourceCovers)

theorem actual_ious_model_ambient (io : IOUS V FP H) :
    ∃ (P : IndexedProblem)(cl : CNClosed P.U P.g),
      Covers P.g ∧ TypedTotal P.U P.g ∧ Satisfies (oldModel P.U P.g cl) V0.Axiom ∧
      (∀ F : Bits → Bits, Represented P.U P.g F →
        (HullSAT P.U P.g F ↔ P.U.mem (fun x => ∃ a : Bits, rawV (F x) a = true))) := by
  obtain ⟨f,hf,he⟩ := PCMOnlyMathematical1068.actual_preSpec
  obtain ⟨P,d,HP,hc⟩ := PCMRawFrameLiteralLanes.actual_exists
  let N := PCMRawFrameLiteralLanes.lanes P d HP
  obtain ⟨K⟩ := ControllerNegativeKernel1067.kernel_of_actual_lanes P N hc f hf he
  obtain ⟨S⟩ := ControllerStageCompile1067.stageKernel f hf he N K
  obtain ⟨A⟩ := candidate_of_stageKernel N S
  exact candidate_model_ambient io N A

#print axioms literal_of_canonical
#print axioms candidate_model_ambient
#print axioms actual_ious_model_ambient
end
end ATG.PaperII.IOUSNative2421
