import RegionCoverage
import PaperIIPCMRunSearchFull

namespace ATG.PaperII.BatchRegion2460
open BatchModel BatchRuntime2449
open BatchRuntime2443 (nativeChecker concretePack sourceSeed generator produced defaultPack packDecode)
open PCMEnum (Routine routineAt)
open PCMKernelClosure (BRep WRep searchRaw)
open PCMRecordCompose (packFields packFields_rep)
open PCMClocked (searchValue)
open PaperI.Native
open ConePack

/-- Feed the actual fixed native roster and producer code outputs,
unmodified, into the fixed verifier. No dynamic interpreter required. -/
def pairFields (ij : Nat × Nat) : Word → Word :=
  packFields [mark, searchRaw (routineAt ij.1), searchRaw (routineAt ij.2)]

theorem pairFields_rep (ij : Nat × Nat) : WRep (pairFields ij) := by
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h
  · rw [h]
    exact PCMMarker.marker_rep
  · rw [h]
    exact PCMRunSearchFull.runSearch _
  · rw [h]
    exact PCMRunSearchFull.runSearch _

theorem pairFields_exact (ij : Nat × Nat) (m : Nat) :
    pairFields ij (List.replicate m true) =
      encode [sourceSeed m, searchValue (routineAt ij.1) (sourceSeed m),
        searchValue (routineAt ij.2) (sourceSeed m)] := rfl

def rosterOf (s : Word) : List Raw :=
  ((ConePack.decode s).getD []).filter (fun F => (RawParser.parse F).isSome)
def packOf (s : Word) : Pack := (packDecode s).getD defaultPack

/-- It suffices to implement the one actual fixed verifier on these
three fields. Its defaults are *exactly* the guarded BRCP defaults. -/
def DataCompiler (r : Routine) : Prop :=
  ∃ f : Word → Bool, BRep f ∧
    ∀ m a b, f (encode [sourceSeed m,a,b]) =
      checkPack (nativeChecker r) m (rosterOf a) (packOf b)

theorem fixedPair_of_data (r : Routine) (hc : DataCompiler r) :
    FixedPairCompiler r := by
  obtain ⟨f,hf,he⟩:=hc
  intro ij
  refine ⟨fun w=>f (pairFields ij w),PCMBooleanComp.boolComp _ _ hf (pairFields_rep ij),?_⟩
  intro m
  change f (pairFields ij (List.replicate m true)) = fixedSuccess r ij m
  rw [pairFields_exact,he]
  rfl

theorem manuscript_coverage_data (r : Routine) (hc : DataCompiler r)
    (br : BRCP (nativeChecker r) legalGenerator concretePack unaryP) :
    ∃ U : Ultrafilter Nat,
      BatchModel.Unbounded (PCMFiniteModel.asLarge U) ∧
      ∀ i, ∃ j, (PCMFiniteModel.asLarge U).mem
        (fun m=>ValidPack (nativeChecker r) m (legalGenerator i m) (concretePack j m)) :=
  manuscript_coverage r (fixedPair_of_data r hc) br

#print axioms pairFields_rep
#print axioms pairFields_exact
#print axioms fixedPair_of_data
#print axioms manuscript_coverage_data
end ATG.PaperII.BatchRegion2460
