import PaperIHardRankAcquire
import PaperIHardSimpleRows

/-! Actual marked trace through zero is acquired from the pure bounded
rank bit graph and the exact physical initial row, with no hidden string
advice. -/
namespace PaperI.HardNative
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.CoordinateResourcePrograms (getN getS getNS getSS numEnv strEnv Value)
open ATG.CanonicalStrings ATG.NonstandardStrings ATG.BoundedSelectorEval
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false

theorem listCodec_flatten_bits (b : Nat) (R : List Bits) :
    (listCodec (bitsCodec b) R.length).encode R=R.flatten := by
  induction R with
  | nil=>rfl
  | cons r rs ih=>
    change r++(listCodec (bitsCodec b) rs.length).encode rs=r++rs.flatten
    rw [ih]

def rankFlat (q : Nat) := (rankRows q).flatten

theorem rankFlat_length (q : Nat) : (rankFlat q).length=(q+2)*width q := by
  have hr:=rankRows_ok q
  have hg : (listCodec (bitsCodec (width q)) (q+2)).good (rankRows q) := by
    apply (listCodec_good _ _ _).mpr
    refine ⟨hr.1,?_⟩
    intro w hw
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hw
    exact beBits_length _ _
  have h: (listCodec (bitsCodec (width q)) (q+2)).encode (rankRows q)=rankFlat q := by
    unfold rankFlat
    rw [←hr.1,listCodec_flatten_bits]
  rw [←h,(listCodec (bitsCodec (width q)) (q+2)).encode_size _ hg,listCodec_size]
  rfl

theorem rankFlat_bit (q i j : Nat) (hi : i<q+2) (hj:j<width q) :
    (rankFlat q).getD (i*width q+j) false=(beBits (width q) i).getD j false := by
  have hr:=rankRows_ok q
  have hg : (listCodec (bitsCodec (width q)) (q+2)).good (rankRows q) := by
    apply (listCodec_good _ _ _).mpr
    refine ⟨hr.1,?_⟩
    intro w hw
    obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hw
    exact beBits_length _ _
  have h: (listCodec (bitsCodec (width q)) (q+2)).encode (rankRows q)=rankFlat q := by
    unfold rankFlat;rw [←hr.1,listCodec_flatten_bits]
  rw [←h]
  have hb:=listCodec_getD (bitsCodec (width q)) (q+2) (rankRows q) hg [] hi hj
  change ((listCodec (bitsCodec (width q)) (q+2)).encode (rankRows q)).getD (i*width q+j) false=
    ((rankRows q).getD i []).getD j false at hb
  rw [hb]
  change ((rankRows q).getD i []).getD j false=_
  have he : (rankRows q).getD i []=beBits (width q) i := by
    simp [rankRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hi]
  rw [he]

def zeroWord (q n : Nat) : Bits := mark (rankFlat q++simpleWire q n 0 0 0)

theorem zeroWord_length (q n : Nat) : (zeroWord q n).length=(q+2)*width q+q+2+(n+2)+8+1 := by
  simp [zeroWord,mark,rankFlat_length,simpleWire_length,wireCodec_size,tapes,outWidth]
  omega

theorem zeroWord_valid (L : Layout) (H : Fits L) (F : Bits) :
    checkPackedTrace .search (marked L) (mark F) 0 (zeroWord L.q F.length)=true := by
  have hp:=marked_valid L H
  have hrows : checkRows .search (some (code L)) F 0 [initial .search (some (code L)) 0]=true := by
    exact (checkRows_exact _ _ _ _ _).mpr (by simp [RowsSem,Chain])
  have h:=checked_packed_roundtrip_valid hp hrows
  rw [cfg_initial L H] at h
  change checkPackedTrace .search (marked L) (mark F) 0
    (mark ((listCodec (bitsCodec (width L.q)) (L.q+2)).encode (rankRows L.q) ++
      ((wireCodec .search L.q F.length 0).encode (encodeWire .search L.q F.length 0 (cfg 0 0 0 []))++[])))=true at h
  have hr: (rankRows L.q).length=L.q+2 := (rankRows_ok _).1
  rw [List.append_nil,←hr,listCodec_flatten_bits,cfg_wire_exact] at h
  exact h

/-- The zero word's only non-rank one bits are initial state, input/head
origins, zero output length, and the final marker. -/
theorem zeroWord_bit (q n x : Nat) :
    (zeroWord q n).getD x false=true↔
    (∃ i≤q+1,∃ j<width q,x=i*width q+j∧(beBits (width q) i).getD j false=true) ∨
    x=(q+2)*width q∨x=(q+2)*width q+q+2∨x=(q+2)*width q+q+2+(n+2)∨
    x=(q+2)*width q+q+2+(n+2)+1∨x=(q+2)*width q+q+2+(n+2)+6∨
    x=(q+2)*width q+q+2+(n+2)+8 := by
  let R:=(q+2)*width q
  have hRl:(rankFlat q).length=R := rankFlat_length q
  have hb:0<width q := by unfold width;omega
  have hrow:(simpleWire q n 0 0 0).length=q+2+(n+2)+8 := by
    rw [simpleWire_length];simp [wireCodec_size,tapes,outWidth]
  by_cases hx:x<R
  · have hi:x/width q<q+2 := (Nat.div_lt_iff_lt_mul hb).mpr hx
    have hj:x%width q<width q := Nat.mod_lt _ hb
    have he:x=x/width q*width q+x%width q := by
      rw [Nat.mul_comm];exact (Nat.mod_add_div x (width q)).symm.trans (Nat.add_comm _ _)
    have hk:x<(rankFlat q++simpleWire q n 0 0 0).length := by rw [List.length_append,hRl];omega
    unfold zeroWord
    rw [mark_getD_data hk,append_getD_left _ _ _ (hRl.symm ▸ hx)]
    constructor
    · intro h
      refine Or.inl ⟨x/width q,by omega,x%width q,hj,he,?_⟩
      have hh:=rankFlat_bit q _ _ hi hj
      rw [←he] at hh
      exact hh.symm.trans h
    · intro h
      rcases h with ⟨i,hi',j,hj',he',hh⟩|h
      · rw [he',rankFlat_bit q i j (by omega) hj'];exact hh
      · unfold R at hx
        omega
  · by_cases hh:x<R+(q+2+(n+2)+8)
    · have hdata:x<(rankFlat q++simpleWire q n 0 0 0).length := by rw [List.length_append,hRl,hrow];omega
      have hidx:x=R+(x-R) := by omega
      unfold zeroWord
      rw [mark_getD_data hdata,hidx,←hRl,append_getD_right]
      rw [hRl]
      have hw:x-R<(wireCodec .search q n 0).size := by rw [←simpleWire_length q n 0 0 0,hrow];omega
      rw [simpleWire_bit _ _ _ _ _ _ (by omega) (by omega) hw]
      constructor
      · intro h
        right;omega
      · rintro (⟨i,hi',j,hj',he,hh'⟩|h)
        · have hb:i*width q+j<R := by
            calc
              i*width q+j < i*width q+width q := by omega
              _=(i+1)*width q := by ring
              _≤R := Nat.mul_le_mul_right _ (by omega)
          omega
        · omega
    · have hmark : (rankFlat q++simpleWire q n 0 0 0).length=R+(q+2+(n+2)+8) := by rw [List.length_append,hRl,hrow]
      unfold zeroWord mark
      rw [show x=(rankFlat q++simpleWire q n 0 0 0).length+(x-(rankFlat q++simpleWire q n 0 0 0).length) by omega,append_getD_right]
      rw [hmark]
      constructor
      · intro h
        have hz : x-(R+(q+2+(n+2)+8))=0 := by
          cases he:x-(R+(q+2+(n+2)+8)) <;> simp_all [List.getD_eq_getElem?_getD]
        right;omega
      · rintro (⟨i,hi,j,hj,he,h⟩|h)
        · have hb:i*width q+j<R := by
            calc
              i*width q+j < i*width q+width q := by omega
              _=(i+1)*width q := by ring
              _≤R := Nat.mul_le_mul_right _ (by omega)
          omega
        · have hz:x=R+(q+2+(n+2)+8) := by omega
          rw [hz];simp

#print axioms listCodec_flatten_bits
#print axioms rankFlat_length
#print axioms rankFlat_bit
#print axioms zeroWord_length
#print axioms zeroWord_valid
#print axioms zeroWord_bit
end
end PaperI.HardNative
