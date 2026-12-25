import PaperIIPCMRecordSlices

/-! Exact arbitrary raw length order using the actual native
length-delimited split. Overlong queries reject to empty before any
content is emitted, which distinguishes every strict overrun (and zero
length remains a valid empty prefix). -/
namespace ATG.PaperII.PCMRecordLengthOrder
open PaperI.Native PCMKernelClosure PCMRecordSlices

def lenLE (f g:Word→Word) (w:Word):Bool:=
  (f w).length == (takeBy f g w).length

theorem takeBy_total (f g:Word→Word) (w:Word) :
    takeBy f g w=if (f w).length≤(g w).length then
      (g w).take (f w).length else [] := by
  unfold takeBy splitRaw
  rw [PCMLeft.left_semantics]
  rw [(RawParser.readUnaryHeader_iff _ _ _).mpr rfl]

theorem lenLE_exact (f g:Word→Word) (w:Word) :
    lenLE f g w=true ↔ (f w).length≤(g w).length := by
  unfold lenLE
  rw [takeBy_total]
  by_cases h:(f w).length≤(g w).length
  · simp [h,List.length_take,Nat.min_eq_left h]
  · have hpos:(f w).length≠0:=by omega
    simp [h,hpos]

theorem lenLE_rep (f g:Word→Word) (hf:WRep f) (hg:WRep g) : BRep (lenLE f g) := by
  have h:=PCMBooleanComp.boolComp PCMRecordLocal.lengthEq
    (fun w=>pairRaw (f w) (takeBy f g w)) PCMRecordLocal.lengthEq_rep
    (PCMPairFull.pair _ _ hf (takeBy_rep _ _ hf hg))
  simpa [PCMRecordLocal.lengthEq,lenLE,left_pair,right_pair] using h

#print axioms takeBy_total
#print axioms lenLE_exact
#print axioms lenLE_rep
end ATG.PaperII.PCMRecordLengthOrder
