import FixedPair

namespace ATG.PaperII.BatchRegion2460
open BatchModel BatchRuntime2449
open BatchRuntime2443 (nativeChecker sourceSeed)
open PCMEnum (Routine)
open PCMKernelClosure (BRep WRep decisionRaw strip decisionRaw_rep)
open PCMRecordCompose (packFields packFields_rep)
open PCMRecordFields (nth nth_rep nth_encode)
open PCMClocked (decisionValue)
open PaperI.Native
open ConePack

def dataInput (m : Nat) (a b : Word) : Word := encode [sourceSeed m,a,b]
def rowCheck (L : List Raw) (p : Pack) : Bool :=
  (p.rows.map Row.raw == L) &&
  p.rows.all (fun r => (RawParser.parse r.raw).isSome) &&
  p.rows.all (fun r => !r.bit || val r.raw r.witness)

/-- These are parser / renderer obligations on actual concrete
data only. The receipt check is the original fixed physical r. -/
structure DataKernels where
  rows : Word → Bool
  rows_rep : BRep rows
  rows_exact : ∀ m a b, rows (dataInput m a b) = rowCheck (rosterOf a) (packOf b)
  empty : Word → Bool
  empty_rep : BRep empty
  empty_exact : ∀ m a b, empty (dataInput m a b) = (negativeRaws (packOf b)).isEmpty
  resid : Word → Word
  resid_rep : WRep resid
  resid_exact : ∀ m a b, resid (dataInput m a b) = residual (negativeRaws (packOf b))
  receipt : Word → Word
  receipt_rep : WRep receipt
  receipt_exact : ∀ m a b, receipt (dataInput m a b) = (packOf b).receipt

def checkerArg (K : DataKernels) : Word → Word :=
  fun w => strip (packFields [nth 0,K.resid,K.receipt] w)

theorem checkerArg_rep (K : DataKernels) : WRep (checkerArg K) := by
  apply PCMWordCompFull.wordComp _ _ PCMStrip.strip_rep
  apply packFields_rep
  intro f hf
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h
  · rw [h]; exact nth_rep _
  · rw [h]; exact K.resid_rep
  · rw [h]; exact K.receipt_rep

theorem cone_mark_strip (L : List Word) : mark (strip (encode L)) = encode L := by
  cases L with
  | nil => rfl
  | cons a L =>
    change mark (strip (mark (List.replicate a.length true++[false]++a++encode L))) =
      mark (List.replicate a.length true++[false]++a++encode L)
    simp [strip,unmark_mark]

theorem checkerArg_exact (K : DataKernels) (m : Nat) (a b : Word) :
    mark (checkerArg K (dataInput m a b)) =
      encode [sourceSeed m,residual (negativeRaws (packOf b)),(packOf b).receipt] := by
  unfold checkerArg packFields
  rw [cone_mark_strip]
  have h0 : nth 0 (dataInput m a b) = sourceSeed m := by
    exact nth_encode _ _ (by simp)
  simp only [List.map_cons,List.map_nil,h0,K.resid_exact,K.receipt_exact]

def dataCheck (r : Routine) (K : DataKernels) : Word → Bool :=
  fun w=> K.rows w && (K.empty w || decisionRaw r (checkerArg K w))

theorem dataCheck_rep (r : Routine) (K : DataKernels) : BRep (dataCheck r K) :=
  PCMConjunctionFull.conjunction _ _ K.rows_rep
    (PCMBooleanClosure.disjunction _ _ K.empty_rep
      (PCMBooleanComp.boolComp _ _ (decisionRaw_rep r) (checkerArg_rep K)))

theorem dataCheck_exact (r : Routine) (K : DataKernels) (m : Nat) (a b : Word) :
    dataCheck r K (dataInput m a b) =
      checkPack (nativeChecker r) m (rosterOf a) (packOf b) := by
  unfold dataCheck decisionRaw
  rw [K.rows_exact,K.empty_exact,checkerArg_exact]
  rfl

theorem dataCompiler (r : Routine) (K : DataKernels) : DataCompiler r :=
  ⟨dataCheck r K,dataCheck_rep r K,dataCheck_exact r K⟩

#print axioms checkerArg_rep
#print axioms cone_mark_strip
#print axioms checkerArg_exact
#print axioms dataCheck_rep
#print axioms dataCheck_exact
#print axioms dataCompiler
end ATG.PaperII.BatchRegion2460
