import IOUSNativeCore2445
import IOUSLiteral2445
import PaperIIPCMOnlyMathematical1068
import PaperIISourceV0Comprehension1070

set_option maxHeartbeats 1200000
namespace ATG.PaperII.IOUSNative2421
open PaperI.Native PCMClosure PCMClockedChecker PCMClocked PCMEnum
open PCMFinite PCMFiniteModel PCMNumericTrace PCMLiteralLearner PCMKernelClosure
open PCMCanonicalLaneLCC PCMSourceNormalization PCMSourceCoverage
open PCMLCCSourceBridge PCMIndexedPrefix DynamicLCC
open SourceModel SaturatedSourceHull Set Filter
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

/-- The very same controller model witnesses both TypedTotal and exact
    ambient-vs-hull SAT agreement, retaining the old V0 axiom proof. -/
theorem candidate_model_ambient (io : IOUS V FP H) (N : LiteralLanes) (C : Candidate N) :
    ∃ (P : IndexedProblem)(cl : CNClosed P.U P.g),
      Covers P.g ∧ TypedTotal P.U P.g ∧ Satisfies (oldModel P.U P.g cl) V0.Axiom ∧
      (∀ F : PaperI.Native.Bits → PaperI.Native.Bits, Represented P.U P.g F →
        (HullSAT P.U P.g F ↔ P.U.mem (fun x => ∃ a : PaperI.Native.Bits, rawV (F x) a = true))) := by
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
      (∀ F : PaperI.Native.Bits → PaperI.Native.Bits, Represented P.U P.g F →
        (HullSAT P.U P.g F ↔ P.U.mem (fun x => ∃ a : PaperI.Native.Bits, rawV (F x) a = true))) := by
  obtain ⟨f,hf,he⟩ := PCMOnlyMathematical1068.actual_preSpec
  obtain ⟨P,d,HP,hc⟩ := PCMRawFrameLiteralLanes.actual_exists
  let N := PCMRawFrameLiteralLanes.lanes P d HP
  obtain ⟨K⟩ := ControllerNegativeKernel1067.kernel_of_actual_lanes P N hc f hf he
  obtain ⟨S⟩ := ControllerStageCompile1067.stageKernel f hf he N K
  obtain ⟨A⟩ := candidate_of_stageKernel N S
  exact candidate_model_ambient io N A

#print axioms candidate_model_ambient
#print axioms actual_ious_model_ambient
end
end ATG.PaperII.IOUSNative2421
