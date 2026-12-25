import PaperIISourcePackedBridge
/-! Exact rightmost-cell deletion on the physical packed tape. This
is the data invariant for reverse cleanup, not yet a completed
runtime cleanup controller. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000
namespace ATG.PaperII.SourcePackedCleanupCells
open ATG.PaperII.KeyMove ATG.PaperII.SourcePackedCells

def supported (m : Nat) (f : Nat→Nat) := ∀ j,m<j→f j=0

theorem supported_zero : supported 0 (fun _=>0) := by intro j _;rfl

theorem supported_write (m j v : Nat) (f : Nat→Nat) (hf:supported m f) :
    supported (max m j) (upd f j v) := by
  intro i hi
  have hj:i≠j:=by omega
  exact (if_neg hj).trans (hf i (by omega))

theorem supported_delete (m : Nat) (f : Nat→Nat) (hf:supported m f) (hm:0<m) :
    supported (m-1) (upd f m 0) := by
  intro j hj
  unfold upd
  split
  · rfl
  · exact hf j (by omega)

/-- One genuine data write and one genuine header write remove the
rightmost allocated nonorigin cell. All older cells stay unchanged. -/
theorem delete_frontier (T m : Nat) (f : Nat→Nat) (ht:2*m+1≤T) (hm:0<m) :
    ((packed T m f).set (2*m+1) 0).set (2*m) 0=
      packed T (m-1) (upd f m 0) := by
  rw [store T m m 0 f ht]
  unfold packed
  rw [tab_set _ _ _ _ (by omega)]
  congr 1
  funext i
  by_cases he:i=2*m
  · subst i
    simp [packedCell,header,Nat.mul_comm 2 m,show m≠0 by omega,show ¬m≤m-1 by omega]
  · rw [if_neg he]
    unfold packedCell
    by_cases hi:i%2=0
    · simp only [hi,if_true]
      have hj:i/2≠m:=by omega
      by_cases hz:i/2=0
      · simp [header,hz]
      · have hc:(i/2≤m)↔(i/2≤m-1):=by omega
        simp only [header,hz,if_false,hc]
    · simp [hi]

theorem clear_origin (T : Nat) (f : Nat→Nat) (ht:1≤T) (hf:supported 0 f) :
    (packed T 0 f).set 1 0=packed T 0 (fun _=>0) := by
  rw [show 1=2*0+1 by decide,store T 0 0 0 f ht]
  congr 1
  funext j
  by_cases hj:j=0
  · simp [upd,hj]
  · simp [upd,hj,hf j (by omega)]

theorem boundary_blank (T m : Nat) (f : Nat→Nat) (ht:2*(m+1)+1≤T)
    (hf:supported m f) :
    (packed T m f).getD (2*(m+1)) 0=0 ∧
    (packed T m f).getD (2*(m+1)+1) 0=0 := by
  rw [packed_header T m (m+1) f (by omega),packed_data T m (m+1) f ht]
  simp [header,show ¬m+1≤m by omega,hf (m+1) (by omega)]

#print axioms supported_zero
#print axioms supported_write
#print axioms supported_delete
#print axioms delete_frontier
#print axioms clear_origin
#print axioms boundary_blank
end ATG.PaperII.SourcePackedCleanupCells
