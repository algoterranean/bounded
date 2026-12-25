import PaperIIPCMPermitEventAlgebra
import PaperIIPCMOrdinalFull

/-! An actual latest-prefix conflict discovery scan is a bounded
parameterized table over the genuine ordinal candidates. Only the local
candidate-validation predicate remains a premise. -/
namespace ATG.PaperII.PCMEventDiscovery
open PaperI.Native PCMKernelClosure PCMRecordFields ConePack
open PCMClockIndexed PCMExecutable PCMLiteralLearner PCMFiniteLog PCMEnum
open PCMPermitTableAlgebra PCMPermitEventAlgebra
set_option maxHeartbeats 1000000

/-- Raw candidate query [unary j, unary m, actual candidate word].
The ordinal r is a separately fixed parameter. -/
def conflictCandidate (r:Nat)(w:Word):Bool:=
  decide (Event.conflict r (nth 0 w).length (nth 1 w).length ∈ eventAt (nth 2 w))

theorem conflict_log_iff (r j m s:Nat):
    discover r j m s=true ↔ ∃ t≤s,Event.conflict r j m∈eventAt (wordAt t) :=by
  unfold discover logAt
  simp only [decide_eq_true_eq,List.mem_flatMap,List.mem_range,round,List.mem_cons]
  constructor
  · rintro ⟨t,ht,h|h⟩
    · contradiction
    · exact ⟨t,by omega,h⟩
  · rintro ⟨t,ht,h⟩
    exact ⟨t,by omega,Or.inr h⟩

def roundWord (w:Word):Word:=wordAt (left w).length
theorem roundWord_rep:WRep roundWord:=
  PCMWordCompFull.wordComp (fun w=>wordAt w.length) left PCMOrdinalFull.wordAt_rep PCMLeft.left_rep

def conflictCtx (w:Word):Word:=PCMClockIndexed.fields [fun w=>nth 0 (right w),left] w
theorem conflictCtx_rep:WRep conflictCtx:=by
  apply fields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl
  · exact PCMWordCompFull.wordComp (nth 0) right (nth_rep 0) PCMRight.right_rep
  · exact PCMLeft.left_rep

def conflictCap (w:Word):Word:=nth 1 (right w)
theorem conflictCap_rep:WRep conflictCap:=
  PCMWordCompFull.wordComp (nth 1) right (nth_rep 1) PCMRight.right_rep

def conflictRepack (w:Word):Word:=
  PCMClockIndexed.fields [fun w=>nth 0 (right w),fun w=>nth 1 (right w),roundWord] w
theorem conflictRepack_rep:WRep conflictRepack:=by
  apply fields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with rfl|rfl|rfl
  · exact PCMWordCompFull.wordComp (nth 0) right (nth_rep 0) PCMRight.right_rep
  · exact PCMWordCompFull.wordComp (nth 1) right (nth_rep 1) PCMRight.right_rep
  · exact roundWord_rep

def conflictLocal (r:Nat)(w:Word):Bool:=conflictCandidate r (conflictRepack w)

def conflictScan (r:Nat):Word→Bool:=anyOf (conflictLocal r) conflictCap conflictCtx

theorem conflictScan_rep (K:PTable)(r:Nat)(h:BRep (conflictCandidate r)):BRep (conflictScan r):=
  anyOf_rep K _ _ _ (PCMBooleanComp.boolComp (conflictCandidate r) conflictRepack h conflictRepack_rep)
    conflictCap_rep conflictCtx_rep

theorem repack_exact (w:Word)(i:Nat):
    conflictRepack (pairRaw (List.replicate i true) (conflictCtx w))=
      encode [nth 0 (right w),left w,wordAt i] :=by
  have h0:nth 0 (encode [nth 0 (right w),left w])=nth 0 (right w):=nth_encode _ _ (by simp)
  have h1:nth 1 (encode [nth 0 (right w),left w])=left w:=nth_encode _ _ (by simp)
  simp [conflictRepack,PCMClockIndexed.fields,conflictCtx,left_pair,right_pair,h0,h1,roundWord]

theorem conflictScan_exact (r:Nat)(w:Word):conflictScan r w=discoverW r w :=by
  apply Bool.eq_iff_iff.mpr
  rw [conflictScan,anyOf_exact,discoverW,conflict_log_iff]
  simp only [conflictCap,conflictLocal,repack_exact]
  have h0:nth 0 (encode [nth 0 (right w),left w,wordAt 0])=nth 0 (right w):=nth_encode _ _ (by simp)
  constructor <;> rintro ⟨i,hi,h⟩ <;> refine ⟨i,hi,?_⟩
  all_goals
    have hf0:nth 0 (encode [nth 0 (right w),left w,wordAt i])=nth 0 (right w):=nth_encode _ _ (by simp)
    have hf1:nth 1 (encode [nth 0 (right w),left w,wordAt i])=left w:=nth_encode _ _ (by simp)
    have hf2:nth 2 (encode [nth 0 (right w),left w,wordAt i])=wordAt i:=nth_encode _ _ (by simp)
    simpa [conflictCandidate,hf0,hf1,hf2] using h

theorem discover_rep_of_candidate (K:PTable)(r:Nat)(h:BRep (conflictCandidate r)):
    BRep (discoverW r):=by
  have hp:=conflictScan_rep K r h
  rwa [show conflictScan r=discoverW r from funext (conflictScan_exact r)] at hp

#print axioms conflict_log_iff
#print axioms conflictCtx_rep
#print axioms conflictRepack_rep
#print axioms conflictScan_rep
#print axioms conflictScan_exact
#print axioms discover_rep_of_candidate
end ATG.PaperII.PCMEventDiscovery
