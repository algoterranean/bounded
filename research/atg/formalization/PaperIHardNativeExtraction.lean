import PaperIHardNativeBehavior
import PaperILiveProof

/-! Extract the actual product path from any supplied checked packed
history, not just one newly generated trace. The Boolean coordinates
are the literal marked history's one-hot state bits. -/
namespace PaperI.HardNative
open PaperI.Native PaperI.NativeFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open ATG.TwoSorted
noncomputable section
set_option maxHeartbeats 800000

theorem supplied_rows_runAt (L : Layout) (F : Bits) (T : Nat) (cs : List Config)
    (hc : RowsSem .search (some (code L)) F T cs) :
    ∀ i≤T,cs.getD i (initial .search (some (code L)) T)=runAt L F T i := by
  let d:=initial .search (some (code L)) T
  intro i hi
  induction i with
  | zero=>
    obtain ⟨tail,he⟩:=List.head?_eq_some_iff.mp hc.2.1
    rw [he]
    rfl
  | succ i ih=>
    have hlen := hc.1
    have hstep := (chain_indexed _ cs d).mp hc.2.2 i (by omega)
    rw [hstep,ih (by omega)]
    rfl

theorem supplied_packed_state (L : Layout) (H : Fits L) (F W : Bits) (T i s : Nat)
    (hc : checkPackedTrace .search (marked L) (mark F) T W=true)
    (hi : i≤T) (hs : s≤L.q+1) :
    W.getD (rowBaseN .search L.q (width L.q) F.length T i+s) false=true ↔
      s=(runAt L F T i).state := by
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
  rw [hw',rowBaseN_exact,packed_state_bit hg' hi hs,henc,hr]
  change (oneHot (L.q+2) (runAt L F T i).state).getD s false=true↔_
  rw [oneHot_get (by omega)]
  simp

/-- Every product vertex coordinate can be read directly from the supplied
packed trace whenever that trace's horizon covers the long path. -/
theorem supplied_path_coordinate (L : Layout) (H : Fits L) (F W : Bits) (T j v : Nat)
    (hc : checkPackedTrace .search (marked L) (mark F) T W=true)
    (hn : L.h<F.length) (hT : L.h+2+L.k≤T) (hj : j≤L.k) (hv : v<L.N) :
    W.getD (rowBaseN .search L.q (width L.q) F.length T (L.h+2+j)+pathState L j v) false=true ↔
      v=pathVertex L j := by
  rw [supplied_packed_state L H F W T _ _ hc (by omega)
      (by have h:=(path_live L H j v hj hv).2;omega),
    runAt_long_path L H F T j hn hj]
  change pathState L j v=pathState L j (pathVertex L j)↔_
  unfold pathState
  omega

/-- The clock bound is the manuscript's inclusive (n+2)^j, not a
different trace horizon. Every supplied long history already contains
the entire layered path at its physical state coordinates. -/
theorem supplied_clock_path (L : Layout) (H : Fits L) (F W : Bits) (d j v : Nat)
    (hc : checkPackedTrace .search (marked L) (mark F) ((F.length+2)^d) W=true)
    (hn : L.h<F.length) (hd : 2≤d) (hk : L.k≤L.h+1) (hj : j≤L.k) (hv : v<L.N) :
    W.getD (rowBaseN .search L.q (width L.q) F.length ((F.length+2)^d)
      (L.h+2+j)+pathState L j v) false=true ↔ v=pathVertex L j :=
  supplied_path_coordinate L H F W _ _ _ hc hn
    (by have hh:=long_clock_covers L F.length d hn hd hk;omega) hj hv

/-- The extracted one-hot coordinates, indexed by layer and vertex, are
already all the genuine path witnesses. -/
def pathRead (L : Layout) (F W : Bits) (T : Nat) (j v : Nat) : Bool :=
  W.getD (rowBaseN .search L.q (width L.q) F.length T (L.h+2+j)+pathState L j v) false

theorem pathRead_complete (L : Layout) (H : Fits L) (F W : Bits) (T : Nat)
    (hc : checkPackedTrace .search (marked L) (mark F) T W=true)
    (hn : L.h<F.length) (hT : L.h+2+L.k≤T) :
    pathRead L F W T 0 0=true ∧
    (∀ j≤L.k,∃ v<L.N,∀ u<L.N,pathRead L F W T j u=true↔u=v) ∧
    (∀ j<L.k,∀ u<L.N,∀ v<L.N,pathRead L F W T j u=true→
      pathRead L F W T (j+1) v=true→v=L.next j u) := by
  refine ⟨(supplied_path_coordinate L H F W T 0 0 hc hn hT (Nat.zero_le _) H.npos).mpr rfl,?_,?_⟩
  · intro j hj
    exact ⟨pathVertex L j,pathVertex_bound L H j hj,
      fun u hu=>supplied_path_coordinate L H F W T j u hc hn hT hj hu⟩
  · intro j hj u hu v hv hU hV
    have hu':= (supplied_path_coordinate L H F W T j u hc hn hT hj.le hu).mp hU
    have hv':= (supplied_path_coordinate L H F W T (j+1) v hc hn hT (by omega) hv).mp hV
    rw [hu',hv']
    rfl

#print axioms supplied_rows_runAt
#print axioms supplied_packed_state
#print axioms supplied_path_coordinate
#print axioms supplied_clock_path
#print axioms pathRead_complete
end
end PaperI.HardNative
