import DataKernels
import RowsSemantic

namespace ATG.PaperII.BatchRegion2460
open BatchModel BatchRuntime2443
open PCMEnum PCMKernelClosure
open PCMRecordFields PCMRecordCompose
open PaperI.Native ConePack

structure GuardedData where
  rows : Word → Bool
  rows_rep : BRep rows
  rows_exact : ∀ m a b, rows (dataInput m a b) = rowCheck (rosterOf a) (packOf b)
  empty : Word → Bool
  empty_rep : BRep empty
  empty_exact : ∀ m a b, empty (dataInput m a b) = (negativeRaws (packOf b)).isEmpty
  resid : Word → Word
  resid_rep : WRep resid
  resid_exact : ∀ m a b, rowCheck (rosterOf a) (packOf b)=true →
    resid (dataInput m a b) = residual (negativeRaws (packOf b))
  receipt : Word → Word
  receipt_rep : WRep receipt
  receipt_exact : ∀ m a b, receipt (dataInput m a b) = (packOf b).receipt

def guardedArg (K : GuardedData) : Word→Word :=
  fun w=>strip (packFields [nth 0,K.resid,K.receipt] w)

theorem guardedArg_rep (K : GuardedData) : WRep (guardedArg K) := by
  apply PCMWordCompFull.wordComp _ _ PCMStrip.strip_rep
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h
  · rw [h]; exact nth_rep _
  · rw [h]; exact K.resid_rep
  · rw [h]; exact K.receipt_rep

theorem guardedArg_exact (K : GuardedData) (m : Nat) (a b : Word)
    (h : rowCheck (rosterOf a) (packOf b)=true) :
    mark (guardedArg K (dataInput m a b)) =
      encode [sourceSeed m,residual (negativeRaws (packOf b)),(packOf b).receipt] := by
  unfold guardedArg packFields
  rw [cone_mark_strip]
  have h0 : nth 0 (dataInput m a b) = sourceSeed m := nth_encode _ _ (by simp)
  simp only [List.map_cons,List.map_nil,h0,K.resid_exact _ _ _ h,K.receipt_exact]

def guardedCheck (r : Routine) (K : GuardedData) : Word→Bool :=
  fun w=>K.rows w && (K.empty w || decisionRaw r (guardedArg K w))

theorem guardedCheck_rep (r : Routine) (K : GuardedData) : BRep (guardedCheck r K) :=
  PCMConjunctionFull.conjunction _ _ K.rows_rep
    (PCMBooleanClosure.disjunction _ _ K.empty_rep
      (PCMBooleanComp.boolComp _ _ (decisionRaw_rep r) (guardedArg_rep K)))

theorem guardedCheck_exact (r : Routine) (K : GuardedData) (m : Nat) (a b : Word) :
    guardedCheck r K (dataInput m a b) =
      checkPack (nativeChecker r) m (rosterOf a) (packOf b) := by
  unfold guardedCheck decisionRaw
  rw [K.rows_exact,K.empty_exact]
  cases h : rowCheck (rosterOf a) (packOf b) with
  | false =>
    change (false && _) = (rowCheck (rosterOf a) (packOf b) && _)
    simp only [h,Bool.false_and]
  | true =>
    rw [guardedArg_exact _ _ _ _ h]
    change (true && _) = (rowCheck (rosterOf a) (packOf b) && _)
    simp only [h,Bool.true_and,nativeChecker]

theorem guardedDataCompiler (r : Routine) (K : GuardedData) : DataCompiler r :=
  ⟨guardedCheck r K,guardedCheck_rep r K,guardedCheck_exact r K⟩

theorem rowCheck_negativeLegal (a b : Word)
    (h : rowCheck (rosterOf a) (packOf b)=true) :
    ∀ F∈negativeRaws (packOf b), (RawParser.parse F).isSome=true := by
  unfold rowCheck at h
  obtain ⟨hh,_⟩:=Bool.and_eq_true_iff.mp h
  obtain ⟨_,hl⟩:=Bool.and_eq_true_iff.mp hh
  intro F hf
  unfold negativeRaws at hf
  obtain ⟨row,hr,he⟩:=List.mem_map.mp hf
  rw [←he]
  exact (List.all_eq_true.mp hl) _ (List.mem_filter.mp hr).1

#print axioms guardedArg_rep
#print axioms guardedArg_exact
#print axioms guardedCheck_rep
#print axioms guardedCheck_exact
#print axioms guardedDataCompiler
#print axioms rowCheck_negativeLegal
end ATG.PaperII.BatchRegion2460
