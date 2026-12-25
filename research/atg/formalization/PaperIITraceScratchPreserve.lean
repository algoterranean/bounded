import PaperIITraceDecisionRow
/-! Source-row native transition updates only its five actual virtual
sectors. Thus the scratch region immediately after their last boundary
is invariant under every genuine packed source transition. -/
namespace ATG.PaperII.TraceScratchPreserve
open PaperI.Native PCMVirtualSector
open PCMFiveSector (Packed offset adjacent)
open PCMFiveWrites (RowActions editAll packed_after)
open TraceInputHead (Scratch)

theorem after_frame (R:RowActions) (A:List Nat) (b L:Nat) (H:Nat→Nat) (D:Nat→Nat→Nat)
    (pack:Packed A b L H D) (moves:∀ i<5,moveHead (H i) (R.dir i)≤L)
    (n j:Nat) (hn:n≤5) (hj:offset b L 5≤j) :
    (editAll R b L H A n).getD j 0=A.getD j 0 := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [editAll]
    have h:=edited_frame (editAll R b L H A n) (offset b L n) L (H n) (R.w n) (R.dir n) j
      (pack n (by omega)).head (R.legal n (by omega)).2 (moves n (by omega)) (Or.inr (by
        rw [adjacent]
        have hm:=Nat.mul_le_mul_right (2*L+4) (show n+1≤5 by omega)
        unfold offset at hj ⊢
        omega))
    rw [h,ih (by omega)]

theorem scratch_after (R:RowActions) (A:List Nat) (b L N:Nat) (H:Nat→Nat) (D:Nat→Nat→Nat)
    (pack:Packed A b L H D) (moves:∀ i<5,moveHead (H i) (R.dir i)≤L)
    (scratch:Scratch A (offset b L 5) N) :
    Scratch (editAll R b L H A 5) (offset b L 5) N := by
  refine ⟨?_,?_,(packed_after R A b L H D pack moves 5 (by decide) 0 (by decide)).good⟩
  · rw [after_frame R A b L H D pack moves 5 _ (by decide) (by omega),scratch.boundary]
  · intro j hj hN
    rw [after_frame R A b L H D pack moves 5 _ (by decide) (by omega)]
    exact scratch.tail j hj hN
#print axioms after_frame
#print axioms scratch_after
end ATG.PaperII.TraceScratchPreserve
