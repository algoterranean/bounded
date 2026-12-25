import PaperIICanonicalTraceCropFull
import PaperIISourceReducedClosure
/-! The actual canonical data reduction after native source/record
processors. Only the native fair code generation, full bounded
variable-code simulation and capped clock generation remain from the
original record fields. No polynomial-output-size inference is used. -/
namespace ATG.PaperII.CanonicalTraceCrop
open PaperI.Native SaturatedSourceHull SourceModel SourceMarkerClosure
open SourceReducedClosure

structure SimulatedRecords (P:Problem) : Prop where
  representedCode : Represented P.U P.g (fun x=>Loader.markedCode .decision (code P x))
  fullBoundedData : ∀ i C D,Represented P.U P.g (fullData P i C D)
  representedClock : ∀ i C D,Represented P.U P.g (clockName P i C D)

def actualRemainingRecords (P:Problem) (hg:Covers P.g) (S:SimulatedRecords P) :
    RemainingRecords P :=
  ⟨S.representedCode,fun i C D=>time_name_from_trace_data P hg i C D (S.fullBoundedData i C D),
    fun i C D=>trace_name_from_trace_data P hg i C D (S.fullBoundedData i C D),S.representedClock⟩

theorem actualCanonicalClosure (P:Problem) (hg:Covers P.g) (hh:Covers P.h)
    (S:SimulatedRecords P) : CanonicalClosure P :=
  recordClosure P hg hh (actualRemainingRecords P hg S)

#print axioms actualRemainingRecords
#print axioms actualCanonicalClosure
end ATG.PaperII.CanonicalTraceCrop
