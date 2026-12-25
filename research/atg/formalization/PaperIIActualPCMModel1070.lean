import PaperIIPCMOnlyMathematical1068
import PaperIISourceV0Comprehension1070
/-! The actual PCM model, retained as a model witness rather than
discarded after the earlier VPV syntactic nonproof. The same represented
source carrier now has exact old V0 axioms/comprehension and genuine
typed native SAT totality. No new implementation premise. -/
set_option maxHeartbeats 800000
namespace ATG.PaperII.ActualPCMModel1070
open PaperI.Native PCMKernelClosure ControllerWordOps ControllerSourceAtFinish
open PCMClosure PCMFinite PCMFiniteModel PCMClockedChecker
open PCMLiteralLanes1066 PCMCanonicalLaneLCC PCMCanonicalLaneProblem PCMLCCSourceBridge
open PCMControllerCandidate1066
open PCMIndexedHull DynamicConfigIndexFull
open SourceModel SourceRecRemaining SourceMarkerClosure
open SourceNativeClosure PCMFairScan1065 PCMSourceCoverage PCMFixedLaneSource PCMSourceNormalization
open PCMFairController1065 (CofinalRank rank_fair)
open LiteralVPVSourceHull TypedNativeTotal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open SourceOldBinding1069 SourceV0Comprehension1070
noncomputable section

theorem candidate_model (pcm:PCM V FP PS H PC)(N:LiteralLanes)(C:Candidate N):
    ∃ (P:IndexedProblem)(cl:CNClosed P.U P.g),
      Covers P.g ∧ TypedTotal P.U P.g ∧ Satisfies (oldModel P.U P.g cl) V0.Axiom:=by
  obtain ⟨R,hR⟩:=wrep_has_routine _ (selected_rep N C)
  obtain ⟨U,hu,h⟩:=literal_lane_lcc pcm
  let P:=fairProblem U hu h N (rank C.ready) (rank_cofinal _ C.eventual)
  have hc:=controller_rep U N (rank C.ready) R (fun m=>(hR _).trans (selected_exact N C m))
  have cc:CanonicalClosure P:=canonicalClosure_of_code P sourceCovers laneH_covers hc
  let cl:=cn_of_recursion P.U P.g sourceCovers SourceCNComplete.recursion_native
  refine ⟨P,cl,sourceCovers,?_ ,old_satisfies_V0 P.U P.g cl⟩
  exact PCMIndexedHull.typed_source_total P cc (marker_closed P.U P.g sourceCovers)

theorem actual_pcm_model (pcm:PCM V FP PS H PC):
    ∃ (P:IndexedProblem)(cl:CNClosed P.U P.g),
      Covers P.g ∧ TypedTotal P.U P.g ∧ Satisfies (oldModel P.U P.g cl) V0.Axiom:=by
  obtain ⟨f,hf,he⟩:=PCMOnlyMathematical1068.actual_preSpec
  obtain ⟨P,d,HP,hc⟩:=PCMRawFrameLiteralLanes.actual_exists
  let N:=PCMRawFrameLiteralLanes.lanes P d HP
  obtain ⟨K⟩:=ControllerNegativeKernel1067.kernel_of_actual_lanes P N hc f hf he
  obtain ⟨S⟩:=ControllerStageCompile1067.stageKernel f hf he N K
  obtain ⟨A⟩:=candidate_of_stageKernel N S
  exact candidate_model pcm N A

#print axioms candidate_model
#print axioms actual_pcm_model
end
end ATG.PaperII.ActualPCMModel1070
