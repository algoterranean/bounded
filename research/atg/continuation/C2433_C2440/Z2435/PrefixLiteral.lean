import PrefixClock
import PaperIStandardClocked
import BinaryPVCut

/-! Explicit firstRecord, static rank, and packed clock names for the
specialized physical controller. No represented closure is assumed or
inferred from mere existence. -/
namespace ATG.PaperII.BatchPrefixRuntime
open PaperI.Native Loader ATG.TwoSorted
open PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula PaperI.TransitionProof PaperI.LiveProof

def rankName (C : Code) : Bits :=
  mark (rankWord C.q (width C.q) (rankRows C.q))

theorem rankName_exact (C : Code) : rankPrefix C.q (width C.q) (rankName C)=some (rankRows C.q) := by
  have hg:=rankWord_good (rankRows_ok C.q)
  have hl : (rankWord C.q (width C.q) (rankRows C.q)).length=(C.q+2)*width C.q:=by
    unfold rankWord
    rw [(listCodec _ _).encode_size _ hg,listCodec_size]
    rfl
  unfold rankName rankPrefix mark
  rw [←hl,List.take_append_of_le_length (Nat.le_refl _),List.take_length]
  exact ((listCodec _ _).exact_decode _ _).mpr ⟨hg,rfl⟩

theorem staticName_exact (C : Code) (hc : Legal .decision C) :
    Eval listModel (bodyEnv C.q (width C.q))
      (fun i => if i=0 then markedCode .decision C else rankName C)
      (staticFormula .decision) :=
  (staticFormula_exact _ _ _ _ _).mpr ⟨C,rankRows C.q,serialize_exact _ _ hc,rfl,rankName_exact C,rankRows_ok C.q⟩

def traceName (C : Code) (F : Bits) (T : Nat) (cs : List Config) : Bits :=
  packTrace .decision C.q F.length T (rankRows C.q)
    (cs.map (encodeWire .decision C.q F.length T))

/-- The literal firstRecord name is the explicit encoder of actual
chronological rows and rank; no classical selection of W is needed. -/
theorem firstRecord_name (C : Code) (F : Bits) (T : Nat) (cs : List Config)
    (v : Bool) (hc : Legal .decision C)
    (hf : firstTerminalRows .decision C F T cs)
    (hv : (cs.getD T (initial .decision (some C) T)).state=(if v then C.q else C.q+1)) :
    Eval listModel (dynamicEnv C.q (width C.q) F.length T)
      (traceStrings (markedCode .decision C) (traceName C F T cs) (mark F)) (firstRecord v) := by
  have hp := serialize_exact _ _ hc
  have hrows := (checkRows_exact _ _ _ _ _).mpr hf.1
  have h := checked_packed_roundtrip_valid hp hrows
  change checkPackedTrace .decision (markedCode .decision C) (mark F) T (traceName C F T cs)=true at h
  obtain ⟨R,Z,hg,he,hw⟩ := (checkPacked_exact (unmark_mark F)).mp h
  rw [traceMachine_valid hp] at hg he
  obtain ⟨_,ys,hd,hy⟩ := (wireTrace_exact (unmark_mark F)).mp hw
  rw [traceMachine_valid hp] at hd hy
  have heq := checkRows_unique ((checkRows_exact _ _ _ _ _).mpr hy) hrows
  subst ys
  refine ⟨(valid_native_formula_exact hp).mpr h,?_⟩
  rw [he]
  exact (packed_flags_exact hp hg hd hf.1 v).mpr ⟨hf,hv⟩

def clockName (b T d : Nat) : Bits :=
  packClock T d ((List.range (d+1)).map (fun i=>oneHot (T+1) (PaperI.capped b T i)))

theorem clockName_exact (b T d : Nat) (hb : 1≤b) (ht : 1≤T) (h : T≤b^d) :
    checkPackedClock b T d (clockName b T d)=true := by
  let vs := (List.range (d+1)).map (PaperI.capped b T)
  let W := vs.map (oneHot (T+1))
  have hv : ∀ i, i≤d → vs.getD i 0=PaperI.capped b T i := by
    intro i hi
    simp [vs,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega : i<d+1)]
  have hg : (clockCodec T d).good W := by
    unfold clockCodec
    rw [listCodec_good]
    constructor
    · simp [W,vs]
    · intro w hw
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hw
      rw [←he]; exact oneHot_length _ _
  have hd : decodeList (decodeHot (T+1)) W=some vs := by
    apply decodeList_map
    intro a ha
    obtain ⟨i,hi,he⟩:=List.mem_map.mp ha
    have hcap:=PaperI.capped_eq b T i hb ht
    have hm:=Nat.min_le_left T (b^i)
    exact decodeHot_exact.mpr ⟨by omega,rfl⟩
  have hc : PaperI.ClockCert b T d (fun i=>vs.getD i 0) := by
    constructor
    · change vs.getD 0 0=1
      rw [hv 0 (by omega)];rfl
    constructor
    · intro i hi
      change vs.getD (i+1) 0=min T (b*vs.getD i 0)
      rw [hv _ (by omega),hv _ (by omega)];rfl
    · change vs.getD d 0=T
      rw [hv d (by omega)]
      exact (PaperI.capped_clock_iff b T d hb ht).mpr h
  have hu : unpackClock T d (packClock T d W)=some W := by
    simp [unpackClock,packClock,unmark_mark,((clockCodec T d).exact_decode _ _).mpr ⟨hg,rfl⟩]
  have he : clockName b T d=packClock T d W := by simp [clockName,W,vs,List.map_map,Function.comp_def]
  rw [he]
  simp [checkPackedClock,hu,hd,(checkClockVals_exact _ _ _ _).mpr ⟨by simp [vs],hc⟩]

/-- Concrete checked coordinate packet. Source term and a supplied
actual verdict suffice. The clock is the common internal degree,
independent of the standard source exponent on that coordinate. -/
theorem specialized_literal_packet (C : Code) (x F : Bits) (d T : Nat) (cs : List Config)
    (v : Bool) (hc : Legal .decision C) (hd : d≤x.length+2)
    (ht : ∃ W,Term C (full x F) d T cs W)
    (hv : (cs.getD T (initial .decision (some C) T)).state=(if v then C.q else C.q+1)) :
    let D := code C x
    let Y := cs.map (embed C x)
    Eval listModel (bodyEnv D.q (width D.q))
      (fun i=>if i=0 then markedCode .decision D else rankName D) (staticFormula .decision) ∧
    Eval listModel (dynamicEnv D.q (width D.q) F.length T)
      (traceStrings (markedCode .decision D) (traceName D F T Y) (mark F)) (firstRecord v) ∧
    checkPackedClock (F.length+2) T (commonDegree x) (clockName (F.length+2) T (commonDegree x))=true := by
  dsimp only
  have hC := code_legal C x hc
  obtain ⟨W,hterm⟩:=common_term_sim C x F d T cs hc hd ht
  have hfirst:=hterm.2.1
  have htpos:=hfirst.2.1
  have hb: T≤(F.length+2)^(commonDegree x) :=
    ((term_clock_exact _ _ _ _ _).mp ⟨W,hterm⟩).2.2
  obtain ⟨V,hV⟩:=ht
  have hs:=terminal_state_exact C x F T cs hV.2.1
  have hval : ((cs.map (embed C x)).getD T (initial .decision (some (code C x)) T)).state=
      if v then (code C x).q else (code C x).q+1 := by
    rw [hs,hv]
    cases v <;> simp
  exact ⟨staticName_exact _ hC,firstRecord_name _ _ _ _ _ hC hfirst hval,
    clockName_exact _ _ _ (by omega) htpos hb⟩

open ATG.BinaryPVCut (decodeBits decode_canon_bits)

theorem rankName_bits (C : Code) : (decodeBits (rankName C)).bits=rankName C :=
  decode_canon_bits _ (PaperI.AdviceGrant.marked_canon _)

theorem traceName_bits (C : Code) (F : Bits) (T : Nat) (cs : List Config) :
    (decodeBits (traceName C F T cs)).bits=traceName C F T cs :=
  decode_canon_bits _ (PaperI.AdviceGrant.marked_canon _)

theorem clockName_bits (b T d : Nat) :
    (decodeBits (clockName b T d)).bits=clockName b T d :=
  decode_canon_bits _ (PaperI.AdviceGrant.marked_canon _)

theorem codeName_bits (C : Code) :
    (decodeBits (markedCode .decision C)).bits=markedCode .decision C :=
  decode_canon_bits _ (PaperI.AdviceGrant.marked_canon _)

/-- Exactly the Nat.bits coordinate records required by NativeSolverData.
No additional recoding/marker hypothesis. Actual FP sequence closure is
a separate obligation; this theorem is pointwise. -/
theorem specialized_nat_packet (C : Code) (x F : Bits) (d T : Nat) (cs : List Config)
    (v : Bool) (hc : Legal .decision C) (hd : d≤x.length+2)
    (ht : ∃ W,Term C (full x F) d T cs W)
    (hv : (cs.getD T (initial .decision (some C) T)).state=(if v then C.q else C.q+1)) :
    let D := code C x
    let Y := cs.map (embed C x)
    let E := decodeBits (markedCode .decision D)
    let R := decodeBits (rankName D)
    let Z := decodeBits (traceName D F T Y)
    let W := decodeBits (clockName (F.length+2) T (commonDegree x))
    let A := decodeBits (mark F)
    Eval listModel (bodyEnv D.q (width D.q))
      (fun i=>if i=0 then E.bits else R.bits) (staticFormula .decision) ∧
    Eval listModel (dynamicEnv D.q (width D.q) F.length T)
      (traceStrings E.bits Z.bits A.bits) (firstRecord v) ∧
    checkPackedClock (F.length+2) T (commonDegree x) W.bits=true := by
  dsimp only
  rw [codeName_bits,rankName_bits,traceName_bits,clockName_bits,
    decode_canon_bits _ (PaperI.AdviceGrant.marked_canon F)]
  exact specialized_literal_packet C x F d T cs v hc hd ht hv

#print axioms rankName_bits
#print axioms traceName_bits
#print axioms clockName_bits
#print axioms codeName_bits
#print axioms specialized_nat_packet
#print axioms rankName_exact
#print axioms staticName_exact
#print axioms firstRecord_name
#print axioms clockName_exact
#print axioms specialized_literal_packet
end ATG.PaperII.BatchPrefixRuntime
