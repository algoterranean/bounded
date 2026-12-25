import PaperIIPCMRowsInput
import PaperIIPCMCertificateNativeFacts
/-! The independently compiled RowsInput repacker uses exactly the
certificate front-end's real literal input and normalized time data.
The bridge is definitional, not a semantic substitution of another
record format. -/
namespace ATG.PaperII.PCMRowsInput
open PaperI.Native PCMKernelClosure ConePack PCMTraceDims

theorem input_eq (E F:Word) (c:PCMNativeCert.Cert):
    PCMRowsInput.input E F c=PCMCertificateNative.rawInput E F c := rfl

theorem dataOf_eq (w:Word):PCMRowsInput.dataOf w=PCMCertificateNative.dataOf w := rfl

theorem certificate_dataOf_exact (k:Kind) (E F:Word) (c:PCMNativeCert.Cert) (C:Code) (raw:Word)
    (he:parseMarked k E=some C) (hf:unmark F=some raw):
    PCMCertificateNative.dataOf (PCMCertificateNative.rawInput E F c)=
      data C.q raw (PCMNativeCert.tau c) c.trace 0 :=
  dataOf_exact k E F c C raw he hf

theorem certificate_ctxOf_exact (k:Kind) (E F:Word) (c:PCMNativeCert.Cert) (C:Code) (raw:Word)
    (he:parseMarked k E=some C) (hf:unmark F=some raw):
    ctxOf k (PCMCertificateNative.rawInput E F c)=PCMGlobalTrace.ctx C.q raw (PCMNativeCert.tau c) c.trace
      (encode (rankRows C.q)) (encode (C.rows.map (PCMRecordCanonical.codeRecord C.q))) :=
  ctxOf_exact k E F c C raw he hf

theorem dataExact_native:PCMCertificateNative.DataExact:=by
  intro k E F C raw c he hf
  exact certificate_dataOf_exact k E F c C raw he hf

#print axioms dataExact_native
#print axioms input_eq
#print axioms dataOf_eq
#print axioms certificate_dataOf_exact
#print axioms certificate_ctxOf_exact
end ATG.PaperII.PCMRowsInput

namespace ATG.PaperII.PCMCertificateNative
theorem dataExact_native : DataExact := PCMRowsInput.dataExact_native
#print axioms dataExact_native
end ATG.PaperII.PCMCertificateNative
