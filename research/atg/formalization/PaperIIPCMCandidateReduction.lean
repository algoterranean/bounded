import PaperIIPCMNumericCandidate
import PaperIIPCMPermitCandidates

/-! Both original one-event gates are reduced to the exact three genuine
supplied-certificate interfaces. All other native code/loop/record
composition has been discharged by actual native representatives. -/
namespace ATG.PaperII.PCMCandidateReduction
open PCMKernelClosure PCMConflictVerifier PCMNumericCandidate

theorem permit_from_certificate_kernels (K:CertificateKernels)(A:FirstAcceptKernel)(r:Nat):
    BRep (permitKernel r):=
  PCMPermitCandidates.permit_of_candidates r
    (conflictCandidate_of_certificates K r) (numericCandidate_of_certificates K A r)

#print axioms permit_from_certificate_kernels
end ATG.PaperII.PCMCandidateReduction
