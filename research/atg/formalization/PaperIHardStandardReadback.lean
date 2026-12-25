import PaperIHardStandardTruth

/-! Arbitrary legal native code, not just distinguished hard tables: a
supplied checked packed history yields actual chronology and semantic
final fields. This is the converse needed for exact standard equivalence. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII ATG.PaperII.RawParser
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
noncomputable section
set_option maxHeartbeats 2000000

theorem supplied_general_final (E F Z : Bits) (C : Code) (T : Nat)
    (hp : parseMarked .search E=some C)
    (hc : checkPackedTrace .search E (mark F) T Z=true) :
    ∃ cs : List Config, checkRows .search (some C) F T cs=true ∧
      let c:=cs.getD T (initial .search (some C) T)
      c.output.length≤T ∧
      (bitAt Z (rowBaseN .search C.q (width C.q) F.length T T+C.q)↔c.state=C.q) ∧
      (∀ l≤T,bitAt Z (finalOutLength C.q (width C.q) F.length T l)↔l=c.output.length) ∧
      (∀ i<c.output.length,Z.getD (finalOutBit C.q (width C.q) F.length T i) false=c.output.getD i false) := by
  obtain ⟨R,W,hg,hw,hcheck⟩:=(checkPacked_exact (unmark_mark F)).mp hc
  rw [traceMachine_valid hp] at hg hw
  have hg' : (packedCodec .search C.q F.length T).good (R,W) := hg
  have hw' : Z=packTrace .search C.q F.length T R W := hw
  obtain ⟨_,cs,hcs,hrows⟩:=(wireTrace_exact (unmark_mark F)).mp hcheck
  rw [traceMachine_valid hp] at hcs hrows
  let d:=initial .search (some C) T
  let c:=cs.getD T d
  have hlen := hrows.1
  have hW : W.length=T+1 := (decodeList_length hcs).trans hlen
  have hdec : decodeWire .search C.q F.length T (W.getD T dummyWire)=some c :=
    decodeList_nth hcs dummyWire d (by omega)
  have henc:=decodeWire_canonical hdec
  have hrows' := (checkRows_exact _ _ _ _ _).mpr hrows
  have hInv:=checked_trace_inv hp hrows' T le_rfl
  have hout:c.output.length≤T := hInv.2.2.2.2.2.2
  refine ⟨cs,hrows',hout,?_,?_,?_⟩
  · change bitAt Z (rowBaseN .search C.q (width C.q) F.length T T+C.q)↔c.state=C.q
    unfold bitAt
    rw [hw',rowBaseN_exact,packed_state_bit hg' le_rfl (by omega),henc]
    change (oneHot (C.q+2) c.state).getD C.q false=true↔_
    rw [oneHot_get (by omega)];simp [eq_comm]
  · intro l hl
    change bitAt Z (finalOutLength C.q (width C.q) F.length T l)↔l=c.output.length
    unfold bitAt finalOutLength
    rw [hw',rowBaseN_exact,show rowBase .search C.q F.length T T+outBase .search C.q F.length T+l=
      rowBase .search C.q F.length T T+(outBase .search C.q F.length T+l) by omega,
      packed_outLen_bit hg' le_rfl hl,henc]
    change (oneHot (T+1) c.output.length).getD l false=true↔_
    rw [oneHot_get (by omega)];simp
  · intro i hi
    change i<c.output.length at hi
    change Z.getD (finalOutBit C.q (width C.q) F.length T i) false=c.output.getD i false
    unfold finalOutBit
    rw [hw',rowBaseN_exact,show rowBase .search C.q F.length T T+outBase .search C.q F.length T+(T+1)+i=
      rowBase .search C.q F.length T T+(outBase .search C.q F.length T+(T+1)+i) by omega,
      packed_outBit_bit hg' le_rfl (by omega),henc]
    change (c.output++List.replicate (T+1-c.output.length) false).getD i false=_
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

theorem outputRecord_general_forces (E F Z O Y a : Bits) (C : Code) (T l m : Nat)
    (o : Bits) (hlT:o.length≤T)
    (hlen : ∀ l≤T,bitAt Z (finalOutLength C.q (width C.q) F.length T l)↔l=o.length)
    (hbit : ∀ i<o.length,Z.getD (finalOutBit C.q (width C.q) F.length T i) false=o.getD i false)
    (ho : Eval listModel (lowerNums listModel C.q (width C.q) F.length T l m)
      (lowerStrs listModel E Z (mark F) O Y a) outputRecord) : O=mark o := by
  obtain ⟨hl,hb,hO,hm,hbits⟩:=(outputRecord_eval _ _ _ _ _ _ _ _ _ _ _ _).mp ho
  have heL:l=o.length := (hlen l hl).mp hb
  obtain ⟨hO',hL⟩:=marked_of_length_bit O l hO hm
  rw [hO']
  congr 1
  apply List.ext_getElem
  · omega
  · intro i hi hi'
    have hlt:i<l := hL ▸ hi
    have hb' := hbits i hlt
    have hphys := hbit i hi'
    unfold bitAt at hb'
    rw [hphys] at hb'
    have ho':O.getD i false=O[i]'(by omega) := by simp [List.getD_eq_getElem?_getD,show i<O.length by omega]
    have hval:o.getD i false=o[i] := by simp [List.getD_eq_getElem?_getD,hi']
    rw [ho',hval] at hb'
    rw [List.getElem_take]
    exact Bool.eq_iff_iff.mpr hb'

#print axioms supplied_general_final
#print axioms outputRecord_general_forces
end
end PaperI.HardNative
