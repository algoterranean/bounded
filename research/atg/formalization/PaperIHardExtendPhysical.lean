import PaperIHardRepresentedZero

/-! Exact physical row coordinates for long hard histories, independent of
the horizon capacity. -/
namespace PaperI.HardNative
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open ATG.TwoSorted
noncomputable section
set_option maxHeartbeats 1500000

def longState (L : Layout) (F : Bits) (i : Nat) := (runAt L F 0 i).state

theorem runAt_long_simple (L : Layout) (H : Fits L) (F : Bits) (hn : L.h<F.length) (T i : Nat) :
    runAt L F T i=cfg T (longState L F i) (min i (L.h+1)) [] := by
  by_cases hi:i=0
  · subst i; rw [runAt,cfg_initial L H]; simp [longState,runAt,cfg_initial L H,cfg]
  · by_cases h:i≤L.h+1
    · have he:i=(i-1)+1 := by omega
      rw [he,runAt_trie L H F T (i-1) (by omega) (by omega)]
      unfold longState
      rw [runAt_trie L H F 0 (i-1) (by omega) (by omega)]
      rw [min_eq_left (by omega)]
      rfl
    · by_cases hp:i≤L.h+2+L.k
      · have he:i=L.h+2+(i-(L.h+2)) := by omega
        rw [he,runAt_long_path L H F T _ hn (by omega)]
        unfold longState
        rw [runAt_long_path L H F 0 _ hn (by omega),min_eq_right (by omega)]
        rfl
      · have hr : L.h+3+L.k ≤ i := by omega
        have f (u : Nat) : runAt L F u i=cfg u (L.q+1) (L.h+1) [] := by
          rw [runAt_freeze L F u (L.h+3+L.k) i hr (by rw [runAt_long_reject L H F u hn]; simp [cfg]),runAt_long_reject L H F u hn]
        rw [f T]; unfold longState; rw [f 0,min_eq_right (by omega)]; rfl

theorem longState_bound (L : Layout) (H : Fits L) (F : Bits) (hn : L.h<F.length) (i : Nat) :
    longState L F i≤L.q+1 := by
  by_cases hi:i=0
  · subst i; simp [longState,runAt,cfg_initial L H,cfg]
  · by_cases h:i≤L.h+1
    · have he:i=(i-1)+1 := by omega
      unfold longState; rw [he,runAt_trie L H F 0 _ (by omega) (by omega)]
      have ht:=trieNode_bounds F (i-1)
      have hf : trieNode F (i-1)<trieEnd L := ht.2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
      exact (trie_live L H _ hf).le.trans (Nat.le_succ _)
    · by_cases hp:i≤L.h+2+L.k
      · have he:i=L.h+2+(i-(L.h+2)) := by omega
        unfold longState; rw [he,runAt_long_path L H F 0 _ hn (by omega)]
        exact (path_live L H _ _ (by omega) (pathVertex_bound L H _ (by omega))).2.le.trans (Nat.le_succ _)
      · unfold longState
        rw [runAt_freeze L F 0 (L.h+3+L.k) i (by omega)
           (by rw [runAt_long_reject L H F 0 hn]; simp [cfg]),runAt_long_reject L H F 0 hn]
        rfl

theorem supplied_long_row (L : Layout) (H : Fits L) (F W : Bits) (hn : L.h<F.length) (T i x : Nat)
    (hc : checkPackedTrace .search (marked L) (mark F) T W=true)
    (hi:i≤T) (hx:x<(wireCodec .search L.q F.length T).size) :
    W.getD (rowBase .search L.q F.length T i+x) false=true ↔
    x=longState L F i ∨ x=L.q+2+min i (L.h+1) ∨ x=L.q+2+(F.length+2) ∨
    x=L.q+2+(F.length+2)+(T+1) ∨ x=L.q+2+(F.length+2)+6*(T+1) := by
  have hp := marked_valid L H
  obtain ⟨R,Z,hg,hw,hcheck⟩:=(checkPacked_exact (unmark_mark F)).mp hc
  rw [traceMachine_valid hp] at hg hw
  have hg' : (packedCodec .search L.q F.length T).good (R,Z) := hg
  have hw' : W=packTrace .search L.q F.length T R Z := hw
  obtain ⟨_,cs,hcs,hrows⟩:=(wireTrace_exact (unmark_mark F)).mp hcheck
  rw [traceMachine_valid hp] at hcs hrows
  let d:=initial .search (some (code L)) T
  have hlen := hrows.1
  have hZ : Z.length=T+1 := (decodeList_length hcs).trans hlen
  have hdec : decodeWire .search L.q F.length T (Z.getD i dummyWire)=some (cs.getD i d) :=
    decodeList_nth hcs dummyWire d (by omega)
  have henc:=decodeWire_canonical hdec
  have hr:=supplied_rows_runAt L F T cs hrows i hi
  rw [hw',packed_row_bit hg' dummyWire hi hx,henc,hr,runAt_long_simple L H F hn,cfg_wire_exact]
  exact simpleWire_bit _ _ _ _ _ _ (longState_bound L H F hn i) (by omega) hx

theorem supplied_rank_decode (L : Layout) (H : Fits L) (F W : Bits) (T : Nat)
    (hc : checkPackedTrace .search (marked L) (mark F) T W=true) :
    ∃ R,rankPrefix L.q (width L.q) W=some R∧RankOK L.q (width L.q) R := by
  obtain ⟨R,Z,hg,hw,hcheck⟩:=(checkPacked_exact (unmark_mark F)).mp hc
  rw [traceMachine_valid (marked_valid L H)] at hg hw
  have hR := ((wireTrace_exact (unmark_mark F)).mp hcheck).1
  rw [traceMachine_valid (marked_valid L H)] at hR
  rw [hw]
  exact ⟨R,rank_prefix_pack hg,hR⟩

theorem supplied_long_size (L : Layout) (H : Fits L) (F W : Bits) (T : Nat)
    (hc : checkPackedTrace .search (marked L) (mark F) T W=true) :
    W.length=(L.q+2)*width L.q+(T+1)*(wireCodec .search L.q F.length T).size+1 ∧
    bitAt W ((L.q+2)*width L.q+(T+1)*(wireCodec .search L.q F.length T).size) := by
  obtain ⟨R,Z,hg,hw,_⟩:=(checkPacked_exact (unmark_mark F)).mp hc
  rw [traceMachine_valid (marked_valid L H)] at hg hw
  rw [hw]
  exact packed_length_marker hg

#print axioms runAt_long_simple
#print axioms longState_bound
#print axioms supplied_long_row
#print axioms supplied_rank_decode
#print axioms supplied_long_size
end
end PaperI.HardNative
