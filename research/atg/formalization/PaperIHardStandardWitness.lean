import PaperIHardOriginalLower
import PaperIVirtualMarkedPair

namespace PaperI.HardNative
open ATG.TwoSorted ATG.PaperII ATG.PaperII.RawParser
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open PaperI.PrefixVerifier PaperI.OrdinaryVerifier PaperI.OrdinaryPointwise PaperI.VirtualWordSyntax
noncomputable section
set_option maxHeartbeats 2500000
set_option linter.unusedSimpArgs false

def standardPacked (C : Code) (F : Bits) (T : Nat) (cs : List Config) : Bits :=
  packTrace .search C.q F.length T (rankRows C.q) (cs.map (encodeWire .search C.q F.length T))

theorem standardPacked_good (E F : Bits) (C : Code) (T : Nat) (cs : List Config)
    (hp:parseMarked .search E=some C) (hc:checkRows .search (some C) F T cs=true) :
    (packedCodec .search C.q F.length T).good (rankRows C.q,cs.map (encodeWire .search C.q F.length T)) := by
  refine ⟨rankRows_packable C.q,?_⟩
  obtain ⟨hl,_,_⟩ := (checkRows_exact _ _ _ _ _).mp hc
  rw [listCodec_good]
  constructor
  · simp [hl]
  · intro w hw
    obtain ⟨c,hc',he⟩:=List.mem_map.mp hw
    obtain ⟨i,hi⟩:=List.mem_iff_getElem?.mp hc'
    have hi' : i<cs.length := by obtain ⟨h,_⟩ := List.getElem?_eq_some_iff.mp hi; exact h
    have hidx : cs.getD i (initial .search (some C) T)=c := by simp [List.getD_eq_getElem?_getD,hi]
    have hj:i≤T := by omega
    have hv:=checked_trace_inv hp hc i hj
    rw [hidx] at hv
    rw [←he]
    exact encodeWire_packable hv hj

theorem standardPacked_final (E F : Bits) (C : Code) (T : Nat) (cs : List Config)
    (hp:parseMarked .search E=some C) (hc:checkRows .search (some C) F T cs=true) :
    let c:=cs.getD T (initial .search (some C) T)
    let Z:=standardPacked C F T cs
    c.output.length≤T ∧
    (bitAt Z (rowBaseN .search C.q (width C.q) F.length T T+C.q)↔c.state=C.q) ∧
    bitAt Z (finalOutLength C.q (width C.q) F.length T c.output.length) ∧
    ∀ i<c.output.length, Z.getD (finalOutBit C.q (width C.q) F.length T i) false=c.output.getD i false := by
  let c:=cs.getD T (initial .search (some C) T)
  have hlen:=((checkRows_exact _ _ _ _ _).mp hc).1
  have hg:=standardPacked_good E F C T cs hp hc
  have hInv:=checked_trace_inv hp hc T le_rfl
  have hO:c.output.length≤T:=hInv.2.2.2.2.2.2
  have hmap : (cs.map (encodeWire .search C.q F.length T)).getD T dummyWire=encodeWire .search C.q F.length T c := by
    simp [c,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem (show T<cs.length by omega)]
  dsimp only
  refine ⟨hO,?_,?_,?_⟩
  · unfold bitAt standardPacked
    rw [rowBaseN_exact,packed_state_bit hg le_rfl (by omega),hmap]
    change (oneHot (C.q+2) c.state).getD C.q false=true ↔ _
    rw [oneHot_get (by omega)]
    change (decide (C.q=c.state)=true)↔c.state=C.q
    simp [eq_comm]
  · unfold bitAt standardPacked finalOutLength
    rw [rowBaseN_exact,show rowBase .search C.q F.length T T+outBase .search C.q F.length T+c.output.length=
      rowBase .search C.q F.length T T+(outBase .search C.q F.length T+c.output.length) by omega,
      packed_outLen_bit hg le_rfl hO,hmap]
    change (oneHot (T+1) c.output.length).getD c.output.length false=true
    rw [oneHot_get (by omega)];simp
  · intro i hi
    change i<c.output.length at hi
    change (standardPacked C F T cs).getD (finalOutBit C.q (width C.q) F.length T i) false=c.output.getD i false
    unfold standardPacked finalOutBit
    rw [rowBaseN_exact,show rowBase .search C.q F.length T T+outBase .search C.q F.length T+(T+1)+i=
      rowBase .search C.q F.length T T+(outBase .search C.q F.length T+(T+1)+i) by omega,
      packed_outBit_bit hg le_rfl (by omega),hmap]
    change (c.output++List.replicate (T+1-c.output.length) false).getD i false=_
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_left hi]

theorem pairRecord_standard (q b T l : Nat) (E Z O f w : Bits) :
    Eval listModel (lowerNums listModel q b f.length T l w.length)
      (lowerStrs listModel E Z (mark f) O (pairEncode f w) (mark w)) pairRecord := by
  apply (pairRecord_eval _ _ _ _ _ _ _ _ _ _ _ _).mpr
  refine ⟨by simp [mark],?_,by simp [mark],?_,by simp [pairEncode];omega,?_,?_,?_,?_⟩
  · exact (marked_bit_view f _).mpr (Or.inl rfl)
  · exact (marked_bit_view w _).mpr (Or.inl rfl)
  · let r:=List.replicate f.length true++[false]++f++w
    have hr:r.length=f.length+1+f.length+w.length := by simp [r];omega
    change bitAt (mark r) _
    exact (marked_bit_view r _).mpr (Or.inl hr.symm)
  · unfold bitAt pairEncode
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]
  · intro i hi
    constructor
    · unfold bitAt pairEncode
      simp [List.getD_eq_getElem?_getD,List.getElem?_append_left (by simpa using hi : i<(List.replicate f.length true).length),List.getElem?_replicate,hi]
    · unfold bitAt
      rw [pair_first_data f w i hi,mark_getD_data hi]
  · intro i hi
    unfold bitAt
    rw [pair_second_data f w i hi,mark_getD_data hi]

#print axioms standardPacked_good
#print axioms standardPacked_final
#print axioms pairRecord_standard
end
end PaperI.HardNative
