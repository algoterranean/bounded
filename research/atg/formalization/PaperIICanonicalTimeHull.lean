import PaperIICanonicalTimeExact
import PaperIISourceNativeClosure
import PaperIISourceNativeBounded
/-! The canonical time name is no longer a separate model-adequacy
obligation once the one actual full bounded chronological trace data
has been represented. The witness is a genuine compiled source routine. -/
namespace ATG.PaperII.CanonicalTraceCrop
open PaperI.Native PCMKernelClosure PCMTraceDims
open SourceNativeClosure SourceMarkerClosure SaturatedSourceHull
open SourceModel CanonicalRecords

def fullData (P:Problem) (i C D:Nat) (x:Word):Word:=
  let A:=code P x
  let F:=value (P.g i) x
  let B:=SaturatedSourceHull.budget C D x
  data A.q F B (traceWord A F B) 0

theorem time_name_from_trace_data (P:Problem) (hg:Covers P.g) (i C D:Nat)
    (h:Represented P.U P.g (fullData P i C D)):
    RepresentedNat P.U P.g (timeName P i C D) :=by
  have hr:=wrep_closed P.U P.g hg _ (CanonicalTimeNative.timeWord_rep .decision) _ h
  apply rep_saturate P.U P.g hr
  apply P.U.mono _ P.U.whole
  intro x _
  change List.replicate (timeName P i C D x) true=
    CanonicalTimeNative.timeWord .decision (fullData P i C D x)
  have hA:Loader.Legal .decision (code P x):=SourceCodeBudget.source_code_legal _ _ _ _ _ _
  rw [fullData,CanonicalTimeNative.timeWord_exact (code P x) _ _ hA]
  rfl

#print axioms time_name_from_trace_data
end ATG.PaperII.CanonicalTraceCrop
