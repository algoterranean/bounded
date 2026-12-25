import PaperIIDynamicTraceAssemblyExact
import PaperIIPCMIndexedRecords
import PaperIISourceFiniteEnv
import PaperIISourceCNComplete
/-! Once an actual ordinary variable-code configuration-at-index
emitter is compiled, all represented full bounded traces follow solely
from the represented common controller code. The fixed polynomial
horizon is an actual native word, and every record projection is
obtained in the same source hull. -/
set_option maxHeartbeats 700000
namespace ATG.PaperII.DynamicTraceAssembly
open PaperI.Native PCMKernelClosure PCMRecordFields
open SourceModel SourceNativeClosure SourceMarkerClosure
open SaturatedSourceHull PCMWordCompFull CanonicalClockNative
open PCMIndexedHull
open Loader (Legal markedCode)
noncomputable section

def budgetWord (C D:Nat) (x:Word):Word:=U (C*(x.length+2)^D)

theorem repeat_unary (C n:Nat):
    PCMRecordSelection.repeatAppend (U n) C=U (C*n):=by
  induction C with
  | zero=>simp [PCMRecordSelection.repeatAppend,U]
  | succ C ih=>
    change U n++PCMRecordSelection.repeatAppend (U n) C=_
    rw [ih]
    simp only [U,List.replicate_append_replicate]
    congr 1
    simp [Nat.succ_mul,Nat.add_comm]

theorem budgetWord_rep (C D:Nat):WRep (budgetWord C D):=by
  have h:=PCMRecordSelection.repeatAppend_rep _ (ProducerPower.power_rep D) C
  have he:(fun x=>PCMRecordSelection.repeatAppend (List.replicate ((x.length+2)^D) true) C)=budgetWord C D:=by
    funext x
    exact repeat_unary C ((x.length+2)^D)
  rwa [he] at h

theorem budgetWord_represented (L:Large Word) (g:Nat→SourceModel.Routine) (hg:Covers g) (C D:Nat):
    Represented L g (budgetWord C D):=by
  obtain ⟨R,hR⟩:=wrep_has_routine _ (budgetWord_rep C D)
  obtain ⟨j,hj⟩:=hg R
  exact ⟨j,L.mono (fun x _=>((hj x).trans (hR x)).symm) L.whole⟩

theorem indexedFullData_from_rowAt (P:IndexedProblem) (hg:Covers P.g)
    (f:Word→Word) (hf:WRep f) (he:ActualRowAt f)
    (hCode:Represented P.U P.g (fun x=>markedCode .decision (PCMIndexedHull.code P x))) (i C D:Nat):
    Represented P.U P.g (PCMIndexedHull.fullData P i C D):=by
  let fs:List (Word→Word):=[fun x=>markedCode .decision (PCMIndexedHull.code P x),value (P.g i),budgetWord C D]
  have hF:∀ f∈fs,Represented P.U P.g f:=by
    intro a ha
    simp only [fs,List.mem_cons,List.not_mem_nil,or_false] at ha
    rcases ha with rfl|rfl|rfl
    · exact hCode
    · exact rep_source P.U P.g i
    · exact budgetWord_represented P.U P.g hg C D
  have hinput:=SourceFiniteEnv.finite_rep P.U P.g hg fs hF
  have hfull:=wrep_closed P.U P.g hg (full f) (full_rep f hf) _ hinput
  apply rep_saturate P.U P.g hfull
  apply P.U.mono _ P.U.whole
  intro x _
  have hA:Legal .decision (PCMIndexedHull.code P x):=SourceCodeBudget.source_code_legal _ _ _ _ _ _
  change PCMIndexedHull.fullData P i C D x=
    full f (input (PCMIndexedHull.code P x) (value (P.g i) x) (SaturatedSourceHull.budget C D x))
  rw [full_exact f he _ _ _ hA]
  rfl

theorem indexedSimulatedRecords_from_rowAt (P:IndexedProblem) (hg:Covers P.g)
    (f:Word→Word) (hf:WRep f) (he:ActualRowAt f)
    (hCode:Represented P.U P.g (fun x=>markedCode .decision (PCMIndexedHull.code P x))):
    PCMIndexedHull.ActualSimulatedRecords P :=
  ⟨hCode,fun i C D=>indexedFullData_from_rowAt P hg f hf he hCode i C D⟩

#print axioms repeat_unary
#print axioms budgetWord_rep
#print axioms repeat_unary
#print axioms budgetWord_represented
#print axioms indexedFullData_from_rowAt
#print axioms indexedSimulatedRecords_from_rowAt
end
end ATG.PaperII.DynamicTraceAssembly
