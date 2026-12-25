import PaperIInvalidSearchTrace

namespace PaperI.InvalidSearchTrace
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.TransitionProof PaperI.DynamicProof PaperI.LiveProof PaperI.HardNative
set_option maxHeartbeats 1600000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false

theorem bad_cfg {E : Bits} (hp:parseMarked .search E=none) (T : Nat) :
    initial .search (traceMachine .search E) T=cfg T (traceQ E+1) 0 [] := by
  simp [traceMachine,hp,initial,cfg,tapes,List.replicate_succ]

theorem chain_constant (f : Config→Config) (c : Config) (h:f c=c) (t : Nat) :
    Chain f (List.replicate t c) := by
  induction t with
  | zero=>trivial
  | succ t ih =>
    cases t with
    | zero=>trivial
    | succ t=>change c=f c ∧ Chain f (List.replicate (t+1) c);exact ⟨h.symm,ih⟩

theorem bad_rows {E F : Bits} (hp:parseMarked .search E=none) (T : Nat)
    (R : List Bits) (Z : List WireRow) :
    checkWireTrace .search E (mark F) T R Z=true ↔
      RankOK (traceQ E) (width (traceQ E)) R ∧
      Z=List.replicate (T+1) (encodeWire .search (traceQ E) F.length T (cfg T (traceQ E+1) 0 [])) := by
  rw [wireTrace_exact (unmark_mark F)]
  let M:=traceMachine .search E
  let c:=initial .search M T
  let q:=traceQ E
  have hq:codeQ M=q:=(traceMachine_invalid hp).1
  have hc:c=cfg T (q+1) 0 []:=bad_cfg hp T
  have hfreeze:step .search M F c=c:=invalid_machine_initial_freeze hp
  have hrows:RowsSem .search M F T (List.replicate (T+1) c) := by
    exact ⟨by simp,by simp [List.replicate_succ,c],chain_constant _ _ hfreeze _⟩
  change (RankOK (codeQ M) (width (codeQ M)) R ∧ ∃ cs,
    decodeList (decodeWire .search (codeQ M) F.length T) Z=some cs ∧ RowsSem .search M F T cs) ↔ _
  rw [hq,←hc]
  constructor
  · rintro ⟨hr,cs,hd,hs⟩
    have he:cs=List.replicate (T+1) c:=
      chain_unique _ hs.2.2 hrows.2.2 (hs.2.1.trans hrows.2.1.symm) (hs.1.trans hrows.1.symm)
    have henc := decodeList_canonical (fun _ _ h=>decodeWire_canonical h) hd
    rw [he,List.map_replicate] at henc
    exact ⟨hr,henc⟩
  · rintro ⟨hr,rfl⟩
    have hdec := decodeWire_encode (initial_inv .search M F T) (by omega : 0≤T)
    rw [hq] at hdec
    refine ⟨hr,List.replicate (T+1) c,?_,hrows⟩
    rw [←List.map_replicate]
    apply decodeList_map
    intro x hx
    have he:x=c:=by simpa using hx
    rw [he]
    exact hdec (fun h=>False.elim (by cases h))

theorem good_bad_row (q : Nat) (F : Bits) (T : Nat) :
    (wireCodec .search q F.length T).good
      (encodeWire .search q F.length T (cfg T (q+1) 0 [])) := by
  let M:Option Code:=some ⟨q,[]⟩
  have h:=encodeWire_packable (initial_inv .search M F T) (by omega : 0≤T)
  exact h

theorem invalidBody_on_pack {q T : Nat} {E F : Bits} {R : List Bits} {Z : List WireRow}
    (hg:(packedCodec .search q F.length T).good (R,Z)) :
    Eval listModel (dynamicEnv q (width q) F.length T) (traceStrings E (packTrace .search q F.length T R Z) (mark F)) invalidBody ↔
      Z=List.replicate (T+1) (encodeWire .search q F.length T (cfg T (q+1) 0 [])) := by
  rw [invalidBody_sem]
  let z:=encodeWire .search q F.length T (cfg T (q+1) 0 [])
  have hgZ:Z.length=T+1:=(listCodec_good _ _ _).mp hg.2 |>.1
  have hgz := good_bad_row q F T
  have hp := packed_length_marker hg
  have hf : bitAt (mark F) F.length := by
    simp [mark,bitAt,List.getD_eq_getElem?_getD,List.getElem?_append_right]
  constructor
  · rintro ⟨_,_,_,_,hs⟩
    apply List.ext_getElem
    · simp [hgZ]
    · intro i hi hi'
      have hiT:i≤T:=by omega
      have hgI:=row_good hg dummyWire hiT
      have he : (wireCodec .search q F.length T).encode (Z.getD i dummyWire)=
          (wireCodec .search q F.length T).encode z := by
        apply bits_eq_of_getD
        · rw [(wireCodec _ _ _ _).encode_size _ hgI,(wireCodec _ _ _ _).encode_size _ hgz]
        · intro j hj
          rw [(wireCodec _ _ _ _).encode_size _ hgI] at hj
          have h:=hs i hiT j hj
          unfold bitAt at h
          rw [packed_row_bit hg dummyWire hiT hj] at h
          rw [cfg_wire_exact]
          exact Bool.eq_iff_iff.mpr h
      have hd := ((wireCodec .search q F.length T).exact_decode _ _).mpr ⟨hgI,rfl⟩
      rw [he] at hd
      have hd' := ((wireCodec .search q F.length T).exact_decode _ _).mpr ⟨hgz,rfl⟩
      have hval := Option.some.inj (hd.symm.trans hd')
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,z] using hval
  · intro h
    refine ⟨by simp [mark],hf,hp.1,hp.2,?_⟩
    intro i hi j hj
    unfold bitAt
    rw [packed_row_bit hg dummyWire hi hj,h]
    have hz : (List.replicate (T+1) z).getD i dummyWire=z:=by simp [List.getD_eq_getElem?_getD,List.getElem?_replicate,show i<T+1 by omega]
    rw [hz,cfg_wire_exact]

theorem invalidNativeTrace_exact {E F W : Bits} {T : Nat} (hp:parseMarked .search E=none) :
    Eval listModel (dynamicEnv (traceQ E) (width (traceQ E)) F.length T)
      (traceStrings E W (mark F)) invalidNativeTraceFormula ↔
      checkPackedTrace .search E (mark F) T W=true := by
  let q:=traceQ E
  have hq:codeQ (traceMachine .search E)=q:=(traceMachine_invalid hp).1
  simp only [invalidNativeTraceFormula,Eval,invalidStatic_sem]
  constructor
  · rintro ⟨⟨_,_,R,hr,hR⟩,hb⟩
    have hs:=(invalidBody_sem q F.length T E W (mark F)).mp hb
    obtain ⟨R',Z,hgood,hW⟩:=marked_word_packed hs.2.2.1 hs.2.2.2.1
    subst W
    have hR':R'=R:=Option.some.inj ((rank_prefix_pack hgood).symm.trans hr)
    subst R'
    have hz:=(invalidBody_on_pack hgood).mp hb
    apply (checkPacked_exact (unmark_mark F)).mpr
    rw [hq]
    exact ⟨R,Z,hgood,rfl,(bad_rows hp T R Z).mpr ⟨hR,hz⟩⟩
  · intro h
    obtain ⟨R,Z,hgood,he,hw⟩:=(checkPacked_exact (unmark_mark F)).mp h
    rw [hq] at hgood he
    subst W
    obtain ⟨hr,hz⟩:=(bad_rows hp T R Z).mp hw
    exact ⟨⟨True.intro,hp,R,rank_prefix_pack hgood,hr⟩,(invalidBody_on_pack hgood).mpr hz⟩

theorem invalidNativeTrace_exists {E F : Bits} (hp:parseMarked .search E=none) (T : Nat) :
    ∃ W, Eval listModel (dynamicEnv (traceQ E) (width (traceQ E)) F.length T)
      (traceStrings E W (mark F)) invalidNativeTraceFormula := by
  let q:=traceQ E
  let Z:=List.replicate (T+1) (encodeWire .search q F.length T (cfg T (q+1) 0 []))
  let R:=rankRows q
  have hg : (packedCodec .search q F.length T).good (R,Z) := by
    refine ⟨rankRows_packable q,(listCodec_good _ _ _).mpr ⟨by simp [Z],?_⟩⟩
    intro z hz
    have he:z=encodeWire .search q F.length T (cfg T (q+1) 0 []):=by simpa [Z] using hz
    rw [he];exact good_bad_row q F T
  refine ⟨packTrace .search q F.length T R Z,?_⟩
  exact ⟨(invalidStatic_sem _ _ _ _ _ _ _).mpr ⟨rfl,hp,R,rank_prefix_pack hg,rankRows_ok q⟩,
    (invalidBody_on_pack hg).mpr rfl⟩

#print axioms bad_cfg
#print axioms chain_constant
#print axioms bad_rows
#print axioms good_bad_row
#print axioms invalidBody_on_pack
#print axioms invalidNativeTrace_exact
#print axioms invalidNativeTrace_exists
end PaperI.InvalidSearchTrace
