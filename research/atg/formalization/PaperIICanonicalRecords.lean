import PaperIISourcePrefixBudget
/-! Canonical finite extraction of actual first terminal and packed
records under a supplied polynomial horizon. This is an executable
mathematical constructor, not a choice of arbitrary traces. -/
namespace ATG.PaperII.CanonicalRecords
open PaperI PaperI.Native ATG.PaperII.Loader ATG.PaperII.FairProducer
open ATG.PaperII.SourceModel
abbrev Bits := PaperI.Native.Bits

def records (A : Code) (F : Bits) (t : Nat) : List Config :=
  makeChain (step .decision (some A) F) (initial .decision (some A) t) t

def boundedTime (A : Code) (F : Bits) (B : Nat) : Nat :=
  (firstTerminal (step .decision (some A) F) A.q (initial .decision (some A) B) B).getD 0

def traceWord (A : Code) (F : Bits) (t : Nat) : Bits :=
  packTrace .decision A.q F.length t (rankRows A.q) ((records A F t).map
    (encodeWire .decision A.q F.length t))

def clockWord (b t d : Nat) : Bits :=
  packClock t d (((List.range (d+1)).map (capped b t)).map (oneHot (t+1)))

theorem records_check (A : Code) (F : Bits) (t : Nat) :
    checkRows .decision (some A) F t (records A F t)=true :=
  (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩

theorem records_exact (A : Code) (F : Bits) (d t : Nat) (Z : List Config) (W : Nat→Nat)
    (h:Term A F d t Z W) : Z=records A F t := by
  exact checkRows_unique ((checkRows_exact _ _ _ _ _).mpr h.2.1.1) (records_check A F t)

theorem boundedTime_exact (A : Code) (F : Bits) (B d t : Nat) (Z : List Config) (W : Nat→Nat)
    (hA:Legal .decision A) (h:Term A F d t Z W) (hB:t≤B) : boundedTime A F B=t := by
  let c:=initial .decision (some A) t
  let cb:=initial .decision (some A) B
  have he:=records_exact A F d t Z W h
  have hs (j : Nat) (hj:j≤t) :
      (iterate (step .decision (some A) F) cb j).state=(Z.getD j c).state := by
    have hp:=pad_iterate .decision A F t (B-t) j (serialize_exact _ _ hA) hj
    rw [show t+(B-t)=B by omega] at hp
    have hh:=congrArg Config.state hp
    change (iterate (step .decision (some A) F) cb j).state=
      (iterate (step .decision (some A) F) c j).state at hh
    rw [hh,iterate_chain,he]
    unfold records
    rw [makeChain_getD_at _ _ _ _ _ hj]
  have hterm:A.q≤(iterate (step .decision (some A) F) cb t).state := by
    rw [hs t (Nat.le_refl _)]
    change A.q≤(Z.getD t (initial .decision (some A) t)).state
    rcases h.2.1.2.2.2 with hA|hA <;> omega
  have hlive:∀ j<t,(iterate (step .decision (some A) F) cb j).state<A.q := by
    intro j hj
    rw [hs j (by omega)]
    exact h.2.1.2.2.1 j hj
  have hfirst: firstTerminal (step .decision (some A) F) A.q cb B=some t :=
    (firstTerminal_exact _ _ _ _ _).mpr ⟨hB,hterm,hlive⟩
  unfold boundedTime
  rw [hfirst]
  rfl

theorem traceWord_valid (A : Code) (F : Bits) (t : Nat) (hA:Legal .decision A) :
    checkPackedTrace .decision (markedCode .decision A) (mark F) t (traceWord A F t)=true :=
  checked_packed_roundtrip_valid (serialize_exact _ _ hA) (records_check A F t)

theorem clockWord_valid (b t d : Nat) (hb:1≤b) (ht:1≤t) (h:t≤b^d) :
    checkPackedClock b t d (clockWord b t d)=true := by
  let vs:=(List.range (d+1)).map (capped b t)
  let W:=vs.map (oneHot (t+1))
  have hv:∀ i,i≤d→vs.getD i 0=capped b t i:=by
    intro i hi
    simp [vs,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range (by omega:i<d+1)]
  have hg:(clockCodec t d).good W:=by
    unfold clockCodec
    rw [listCodec_good]
    constructor
    · simp [W,vs]
    · intro w hw
      obtain ⟨a,ha,he⟩:=List.mem_map.mp hw
      rw [←he]; exact oneHot_length _ _
  have hd:decodeList (decodeHot (t+1)) W=some vs:=by
    apply decodeList_map
    intro a ha
    obtain ⟨i,_,he⟩:=List.mem_map.mp ha
    have hh:=capped_eq b t i hb ht
    have hm:=Nat.min_le_left t (b^i)
    exact decodeHot_exact.mpr ⟨by omega,rfl⟩
  have hc:ClockCert b t d (fun i=>vs.getD i 0):=by
    constructor
    · change vs.getD 0 0=1
      rw [hv _ (by omega)]
      rfl
    constructor
    · intro i hi
      change vs.getD (i+1) 0=min t (b*vs.getD i 0)
      rw [hv _ (by omega),hv _ (by omega)]
      rfl
    · change vs.getD d 0=t
      rw [hv _ (by omega)]
      exact (PaperI.capped_clock_iff b t d hb ht).mpr h
  have hu:unpackClock t d (packClock t d W)=some W:=by
    simp [unpackClock,packClock,unmark_mark,((clockCodec t d).exact_decode _ _).mpr ⟨hg,rfl⟩]
  change checkPackedClock b t d (packClock t d W)=true
  simp [checkPackedClock,hu,hd,(checkClockVals_exact _ _ _ _).mpr ⟨by simp [vs],hc⟩]

/-- Explicit canonical extraction, not choice: the mathematical bounded
constructor returns the exact first terminal time and both genuine
packed records whenever the actual terminal and resource cap hold. -/
theorem canonical_extract (A : Code) (F : Bits) (B d t : Nat) (Z : List Config) (W : Nat→Nat)
    (hA:Legal .decision A) (h:Term A F d t Z W) (hB:t≤B) :
    boundedTime A F B=t ∧ records A F (boundedTime A F B)=Z ∧
    checkPackedTrace .decision (markedCode .decision A) (mark F) (boundedTime A F B)
      (traceWord A F (boundedTime A F B))=true ∧
    checkPackedClock (F.length+2) (boundedTime A F B) d
      (clockWord (F.length+2) (boundedTime A F B) d)=true := by
  have he:=boundedTime_exact A F B d t Z W hA h hB
  rw [he]
  refine ⟨rfl,(records_exact A F d t Z W h).symm,traceWord_valid A F t hA,?_⟩
  have hc: t≤(F.length+2)^d := ((term_clock_exact A F d t Z).mp ⟨W,h⟩).2.2
  exact clockWord_valid _ _ _ (by omega) h.2.1.2.1 hc

#print axioms records_check
#print axioms records_exact
#print axioms boundedTime_exact
#print axioms traceWord_valid
#print axioms clockWord_valid
#print axioms canonical_extract
end ATG.PaperII.CanonicalRecords
