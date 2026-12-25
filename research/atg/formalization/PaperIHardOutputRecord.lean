import PaperIHardOmissionBridge
import PaperIRankFormula
import PaperIDynamicProof

/-! The actual append-only output length and data in the final checked
search row, not the pair's original supplied assignment. -/
namespace PaperI.HardNative
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open ATG.PaperII ATG.TwoSorted
noncomputable section
set_option maxHeartbeats 1000000

def finalOutLength (q b n T l : Nat) := rowBaseN .search q b n T T+outBase .search q n T+l
def finalOutBit (q b n T x : Nat) := rowBaseN .search q b n T T+outBase .search q n T+(T+1)+x

theorem supplied_output_exact (L : Layout) (H : Fits L) (F Z : Bits) (T : Nat)
    (hc : checkPackedTrace .search (marked L) (mark F) T Z=true) :
    let c:=runAt L F T T
    c.output.length≤T ∧
    (∀ l≤T, Z.getD (finalOutLength L.q (width L.q) F.length T l) false=true↔l=c.output.length) ∧
    (∀ x<c.output.length,Z.getD (finalOutBit L.q (width L.q) F.length T x) false=c.output.getD x false) := by
  have hp := marked_valid L H
  obtain ⟨R,W,hg,hw,hcheck⟩:=(checkPacked_exact (unmark_mark F)).mp hc
  rw [traceMachine_valid hp] at hg hw
  have hg' : (packedCodec .search L.q F.length T).good (R,W) := hg
  have hw' : Z=packTrace .search L.q F.length T R W := hw
  obtain ⟨_,cs,hcs,hrows⟩:=(wireTrace_exact (unmark_mark F)).mp hcheck
  rw [traceMachine_valid hp] at hcs hrows
  let d:=initial .search (some (code L)) T
  have hlen := hrows.1
  have hW : W.length=T+1 := (decodeList_length hcs).trans hlen
  have hdec : decodeWire .search L.q F.length T (W.getD T dummyWire)=some (cs.getD T d) :=
    decodeList_nth hcs dummyWire d (by omega)
  have henc:=decodeWire_canonical hdec
  have hr:=supplied_rows_runAt L F T cs hrows T le_rfl
  have hv := checked_trace_inv hp ((checkRows_exact _ _ _ _ _).mpr hrows) T le_rfl
  have hout : (cs.getD T d).output.length≤T := hv.2.2.2.2.2.2
  rw [hr] at hout
  dsimp only
  refine ⟨hout,?_,?_⟩
  · intro l hl
    unfold finalOutLength
    rw [hw',rowBaseN_exact,show rowBase .search L.q F.length T T+outBase .search L.q F.length T+l=
      rowBase .search L.q F.length T T+(outBase .search L.q F.length T+l) by omega,
      packed_outLen_bit hg' le_rfl hl,henc,hr]
    change (oneHot (T+1) (runAt L F T T).output.length).getD l false=true↔_
    rw [oneHot_get (by omega)]
    simp
  · intro x hx
    unfold finalOutBit
    rw [hw',rowBaseN_exact,show rowBase .search L.q F.length T T+outBase .search L.q F.length T+(T+1)+x=
      rowBase .search L.q F.length T T+(outBase .search L.q F.length T+(T+1)+x) by omega,
      packed_outBit_bit hg' le_rfl (by omega),henc,hr]
    change ((runAt L F T T).output++List.replicate (T+1-(runAt L F T T).output.length) false).getD x false=_
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hx]

/-- Free numbers q,b,n,T,l; W string 1, actual marked captured output O
string 3. The output length selector and all copied data bits are literal
physical addresses in the genuine final packed row. -/
def outputRecord : Formula :=
  let L:=free 4
  (NativeFormula.and (le L dynT)
    (NativeFormula.and (bit (dynOutLen .search dynT L) 1)
      (NativeFormula.and (eq (len 3) (succ L))
        (NativeFormula.and (bit L 3)
          (all L fun x=>imp (lt x L) (NativeFormula.iff (bit x 3) (bit (dynOutBit .search dynT x) 1))))))) 0

#print axioms supplied_output_exact
end
end PaperI.HardNative
