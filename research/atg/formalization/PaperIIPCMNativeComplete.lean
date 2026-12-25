import PaperIIPCMCheckedRowsNative
import PaperIIPCMCertificateDecisionSearch
import PaperIIPCMCertificateNumericExact
import PaperIIPCMCertificateDataNative
import PaperIIPCMCandidateReduction
import PaperIIPCMRemaining1058
set_option maxHeartbeats 600000
namespace ATG.PaperII.PCMNativeComplete
open PCMKernelClosure PCMConflictVerifier PCMNumericCandidate PCMCertificateNative
open PCMCheckedRowsNative PCMClockedChecker PCMClosure PCMFinite PCMFiniteModel
open Set Filter

/-- The original executable checkedRows Boolean gate has no abstract
event, code, clock, local checker or table representation premise. -/
theorem rowsExact : RowsExact rowsGate :=rowsGate_exact

def certificates : CertificateKernels where
  decisionGate:=PCMCertificateNative.decisionGate rowsGate
  searchGate:=PCMCertificateNative.searchGate rowsGate
  decision_rep:=decisionGate_rep rowsGate rowsGate_rep
  search_rep:=searchGate_rep rowsGate rowsGate_rep
  decision_exact:=decisionGate_exact rowsGate rowsExact PCMRowsInput.dataExact_native
  search_exact:=searchGate_exact rowsGate rowsExact PCMRowsInput.dataExact_native

def numericKernel : FirstAcceptKernel where
  gate:=numericGate rowsGate
  rep:=numericGate_rep rowsGate rowsGate_rep
  exact_gate:=numericGate_exact rowsGate rowsExact PCMRowsInput.dataExact_native

/-- The last genuine ordinary native programming kernel. No event
source, single-candidate verifier, table, clock or row-witness premise. -/
theorem permit (r:Nat):BRep (permitKernel r):=
  PCMCandidateReduction.permit_from_certificate_kernels certificates numericKernel r

theorem programmingComplete : PCMRemaining1058.Remaining :=permit

/-- All sixteen original native programming kernels, without any
additional representation premise. -/
def nativeKernels : Kernels where
  runSearch := PCMRunSearchFull.runSearch
  identity := PCMIdentity.identity_rep
  marker := PCMMarker.marker_rep
  stripMarker := PCMStrip.strip_rep
  leftProjection := PCMLeft.left_rep
  rightProjection := PCMRight.right_rep
  wordComp := PCMWordCompFull.wordComp
  boolComp := PCMBooleanComp.boolComp
  pair := PCMPairFull.pair
  conjunction := PCMConjunctionFull.conjunction
  eq := PCMEquality.eq_rep
  verify := PCMVerifyFull.verify
  boolWord := PCMBoolWordFull.boolWord
  table := PCMTablesNativeFull.table
  permit := permit
  produce := TraceTotal.produce

/-- Actual ordinary concrete PCM model interface, assuming only the
original external PCM coverage hypothesis. No programming obligation
remains. This is not a proof of PCM or an unconditional separation. -/
theorem concrete_pcm_lcc (pcm:PCM V FP PS H PC):
    ∃ U : Ultrafilter Nat, (∀ n, {m : Nat | n<m} ∈ (U : Filter Nat)) ∧
      LCC (asLarge U) H H V PCMExecutable.R :=
  PCMRemaining1058.concrete_pcm_lcc_remaining programmingComplete pcm

#print axioms rowsExact
#print axioms certificates
#print axioms numericKernel
#print axioms permit
#print axioms programmingComplete
#print axioms nativeKernels
#print axioms concrete_pcm_lcc
end ATG.PaperII.PCMNativeComplete
