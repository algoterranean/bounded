import PaperILiveProof
import NonstandardStrings
import NamedHullAbsoluteness
import ChoiceHull

/-! Main Paper I: literal first terminal record for arbitrary decision
code (972 rows per live state), actual packed chronology, same-input
verdict functionality even for different elapsed-time layouts. -/
namespace PaperI.TerminalFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open PaperI.DynamicProof PaperI.TransitionProof PaperI.LiveProof
open ATG.TwoSorted ATG.NonstandardStrings
noncomputable section

def flag (v : Bool) : Formula :=
  (bit (dynState .decision dynT (if v then dynQ else succ dynQ)) 1) 0

def liveFlags : Formula :=
  (NativeFormula.and (lt zero dynT)
    (all dynT fun i=>imp (lt i dynT)
      (NativeFormula.and (NativeFormula.not (bit (dynState .decision i dynQ) 1))
        (NativeFormula.not (bit (dynState .decision i (succ dynQ)) 1))))) 0

def firstRecord (v : Bool) : Formula :=
  .and (validNativeTraceFormula .decision) (.and liveFlags (flag v))

theorem state_bit_of_decoded {C : Code} {raw : Bits} {T i v : Nat}
    {R : List Bits} {Z : List WireRow} {cs : List Config}
    (hg : (packedCodec .decision C.q raw.length T).good (R,Z))
    (hd : decodeList (decodeWire .decision C.q raw.length T) Z=some cs)
    (hs : RowsSem .decision (some C) raw T cs)
    (hi : i≤T) (hv : v≤C.q+1) :
    bitAt (packTrace .decision C.q raw.length T R Z)
      (rowBaseN .decision C.q (width C.q) raw.length T i+v) ↔
    v=(cs.getD i (initial .decision (some C) T)).state := by
  have hlen : Z.length=T+1 := by
    have h := decodeList_length hd
    have h' := hs.1
    omega
  have hdec := decodeList_nth hd dummyWire (initial .decision (some C) T)
    (i:=i) (by omega : i<Z.length)
  have hcode := decodeWire_canonical hdec
  unfold bitAt
  rw [rowBaseN_exact,packed_state_bit hg hi hv,hcode]
  change (oneHot (C.q+2) (cs.getD i (initial .decision (some C) T)).state).getD v false=true ↔ _
  rw [oneHot_get (by omega)]
  simp

theorem flag_eval {q b n T : Nat} {E F W : Bits} (v : Bool) :
    Eval listModel (dynamicEnv q b n T) (traceStrings E W F) (flag v) ↔
    bitAt W (rowBaseN .decision q b n T T+(if v then q else q+1)) := by
  cases v <;> simp [flag,bit,Eval,evalTerm,listModel,traceStrings,dynState,dynBase,dynRankSize,
    dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynQ,dynB,dynN,dynT,dynK,dynamicEnv,
    free,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,rowBaseN,bitAt]

theorem liveFlags_eval {q b n T : Nat} {E F W : Bits} :
    Eval listModel (dynamicEnv q b n T) (traceStrings E W F) liveFlags ↔
    0<T ∧ ∀ i<T,
      ¬bitAt W (rowBaseN .decision q b n T i+q) ∧
      ¬bitAt W (rowBaseN .decision q b n T i+(q+1)) := by
  simp only [liveFlags,NativeFormula.and,lt,zero,dynT,free,all,imp,NativeFormula.not,bit,
    Eval,evalTerm,listModel,traceStrings,dynamicEnv,push]
  -- Explicit arithmetic offset, with the bound variable pushed at index zero.
  simp [dynState,dynBase,dynRankSize,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,
    dynQ,dynB,dynN,dynT,dynK,free,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,
    rowBaseN,bitAt,evalTerm,dynamicEnv,push,Nat.lt_iff_le_and_ne]

theorem packed_flags_exact {C : Code} {E raw : Bits} {T : Nat}
    {R : List Bits} {Z : List WireRow} {cs : List Config}
    (hp : parseMarked .decision E=some C)
    (hg : (packedCodec .decision C.q raw.length T).good (R,Z))
    (hd : decodeList (decodeWire .decision C.q raw.length T) Z=some cs)
    (hs : RowsSem .decision (some C) raw T cs) (v : Bool) :
    Eval listModel (dynamicEnv C.q (width C.q) raw.length T)
      (traceStrings E (packTrace .decision C.q raw.length T R Z) (mark raw))
      (.and liveFlags (flag v)) ↔
    firstTerminalRows .decision C raw T cs ∧
      (cs.getD T (initial .decision (some C) T)).state=(if v then C.q else C.q+1) := by
  simp only [Eval,liveFlags_eval,flag_eval]
  rw [state_bit_of_decoded hg hd hs le_rfl (by cases v <;> simp)]
  have hv (i : Nat) (hi : i<T) := checked_trace_inv hp ((checkRows_exact _ _ _ _ _).mpr hs) i (by omega : i≤T)
  have hh : ∀ i<T, (¬bitAt (packTrace .decision C.q raw.length T R Z)
      (rowBaseN .decision C.q (width C.q) raw.length T i+C.q) ∧
      ¬bitAt (packTrace .decision C.q raw.length T R Z)
      (rowBaseN .decision C.q (width C.q) raw.length T i+(C.q+1))) ↔
      (cs.getD i (initial .decision (some C) T)).state<C.q := by
    intro i hi
    rw [state_bit_of_decoded hg hd hs (by omega) (by omega),
      state_bit_of_decoded hg hd hs (by omega) (by omega)]
    have hb := (hv i hi).1
    change (cs.getD i (initial .decision (some C) T)).state≤C.q+1 at hb
    omega
  constructor
  · rintro ⟨⟨ht,hall⟩,hstate⟩
    refine ⟨⟨hs,ht,fun i hi=>(hh i hi).mp (hall i hi),?_⟩,hstate.symm⟩
    cases v <;> simp_all
  · rintro ⟨⟨_,ht,hall,_⟩,hstate⟩
    exact ⟨⟨ht,fun i hi=>(hh i hi).mpr (hall i hi)⟩,hstate.symm⟩

theorem common_state {C : Code} {E raw : Bits} {a b i : Nat} {xs ys : List Config}
    (hp : parseMarked .decision E=some C)
    (hx : RowsSem .decision (some C) raw a xs)
    (hy : RowsSem .decision (some C) raw b ys) (hab : a≤b) (hi : i≤a) :
    (xs.getD i (initial .decision (some C) a)).state=
    (ys.getD i (initial .decision (some C) b)).state := by
  have h := checked_trace_common_prefix hp hab ((checkRows_exact _ _ _ _ _).mpr hy)
    ((checkRows_exact _ _ _ _ _).mpr hx)
  rw [h]
  unfold projectRows
  rw [getD_map_in (restrictConfig a) _ (initial .decision (some C) b) _
    (by simp [List.length_take,hy.1];omega)]
  rw [getD_take _ _ (by omega : i<a+1)]
  rfl

theorem genuine_first_unique {C : Code} {E raw : Bits} {a b : Nat} {xs ys : List Config}
    (hp : parseMarked .decision E=some C)
    (hx : firstTerminalRows .decision C raw a xs)
    (hy : firstTerminalRows .decision C raw b ys) :
    a=b ∧ (xs.getD a (initial .decision (some C) a)).state=
      (ys.getD b (initial .decision (some C) b)).state := by
  have hab : a≤b := by
    by_contra! h
    have hh := common_state hp hy.1 hx.1 (by omega) (i:=b) le_rfl
    have hl := hx.2.2.1 b h
    rcases hy.2.2.2 with h|h <;> omega
  have hba : b≤a := by
    by_contra! h
    have hh := common_state hp hx.1 hy.1 (by omega) (i:=a) le_rfl
    have hl := hy.2.2.1 a h
    rcases hx.2.2.2 with h|h <;> omega
  have he : a=b := by omega
  subst b
  exact ⟨rfl,common_state hp hx.1 hy.1 le_rfl le_rfl⟩

theorem marker_from_bits {F : Bits} {n : Nat} (hF : F.length=n+1)
    (hb : bitAt F n) : ∃ raw, F=mark raw ∧ raw.length=n := by
  use F.take n
  have hlen : (F.take n).length=n := by simp [hF]
  refine ⟨?_,hlen⟩
  apply bits_eq_of_getD (by simp [hF,mark,hlen])
  intro i hi
  by_cases ht : i<n
  · unfold mark
    rw [append_getD_left _ _ _ (by omega),getD_take _ _ ht]
  · have he : i=n := by omega
    subst i
    have hh := append_getD_right (F.take n) [true] false 0
    simpa [bitAt,mark,hlen,List.getD_eq_getElem?_getD] using hb

theorem firstRecord_sound {q b n T : Nat} {E F W : Bits} {v : Bool}
    (h : Eval listModel (dynamicEnv q b n T) (traceStrings E W F) (firstRecord v)) :
    ∃ C raw R Z cs, parseMarked .decision E=some C ∧ q=C.q ∧ b=width C.q ∧
      F=mark raw ∧ n=raw.length ∧
      (packedCodec .decision C.q raw.length T).good (R,Z) ∧
      W=packTrace .decision C.q raw.length T R Z ∧
      decodeList (decodeWire .decision C.q raw.length T) Z=some cs ∧
      firstTerminalRows .decision C raw T cs ∧
      (cs.getD T (initial .decision (some C) T)).state=(if v then C.q else C.q+1) := by
  have htrace := h.1
  have hstat := htrace.1
  rw [static_rebase,staticFormula_exact] at hstat
  obtain ⟨C,R,hp,hq,_,hRank⟩ := hstat
  subst q
  have hb := rank_forces_width hRank
  subst b
  have hbody := (dynamic_body_local .decision C.q n T E W F).mp htrace.2
  obtain ⟨raw,hF,hn⟩ := marker_from_bits hbody.1 hbody.2.1
  subst F
  subst n
  have hw := (valid_native_formula_exact hp).mp htrace
  obtain ⟨R',Z,hg,hpack,hwire⟩ := (checkPacked_exact (unmark_mark raw)).mp hw
  rw [traceMachine_valid hp] at hg hpack
  obtain ⟨_,cs,hdecode,hsem⟩ := (wireTrace_exact (unmark_mark raw)).mp hwire
  rw [traceMachine_valid hp] at hdecode hsem
  subst W
  obtain ⟨hfirst,hverdict⟩ := (packed_flags_exact hp hg hdecode hsem v).mp h.2
  exact ⟨C,raw,R',Z,cs,hp,rfl,rfl,rfl,rfl,hg,rfl,hdecode,hfirst,hverdict⟩

theorem firstRecord_complete {C : Code} {E raw : Bits} {T : Nat} {v : Bool}
    {cs : List Config} (hp : parseMarked .decision E=some C)
    (hs : firstTerminalRows .decision C raw T cs)
    (hv : (cs.getD T (initial .decision (some C) T)).state=(if v then C.q else C.q+1)) :
    ∃ W, Eval listModel (dynamicEnv C.q (width C.q) raw.length T)
      (traceStrings E W (mark raw)) (firstRecord v) := by
  have hc := (checkRows_exact _ _ _ _ _).mpr hs.1
  let Z := cs.map (encodeWire .decision C.q raw.length T)
  let W := packTrace .decision C.q raw.length T (rankRows C.q) Z
  have h := checked_packed_roundtrip_valid hp hc
  change checkPackedTrace .decision E (mark raw) T W=true at h
  obtain ⟨R',Z',hg,he,hw⟩ := (checkPacked_exact (unmark_mark raw)).mp h
  rw [traceMachine_valid hp] at hg he
  obtain ⟨_,ys,hd,hy⟩ := (wireTrace_exact (unmark_mark raw)).mp hw
  rw [traceMachine_valid hp] at hd hy
  have hyc := checkRows_unique ((checkRows_exact _ _ _ _ _).mpr hy) hc
  subst ys
  refine ⟨W,(valid_native_formula_exact hp).mpr h,?_⟩
  rw [he]
  exact (packed_flags_exact hp hg hd hs.1 v).mpr ⟨hs,hv⟩

theorem standard_firstRecord_functional {q b n t q' b' n' t' : Nat}
    {E F W W' : Bits} {v v' : Bool}
    (h : Eval listModel (dynamicEnv q b n t) (traceStrings E W F) (firstRecord v))
    (h' : Eval listModel (dynamicEnv q' b' n' t') (traceStrings E W' F) (firstRecord v')) :
    t=t' ∧ v=v' := by
  obtain ⟨C,raw,R,Z,cs,hp,_,_,hf,_,_,_,_,ht,hv⟩ := firstRecord_sound h
  obtain ⟨C',raw',R',Z',ys,hp',_,_,hf',_,_,_,_,ht',hv'⟩ := firstRecord_sound h'
  have he := Option.some.inj (hp.symm.trans hp')
  subst C'
  have he' : raw=raw' := by
    have ha := congrArg unmark (hf.symm.trans hf')
    simpa [unmark_mark] using ha
  subst raw'
  obtain ⟨htt,hstate⟩ := genuine_first_unique hp ht ht'
  refine ⟨htt,?_⟩
  rw [hv,hv'] at hstate
  cases v <;> cases v' <;> simp_all

theorem firstRecord_scoped (v : Bool) : formulaScoped 4 3 (firstRecord v) := by
  refine ⟨⟨?_,dynamicBodyFormula_scoped .decision⟩,?_⟩
  · exact ATG.TwoSorted.ChoiceHull.formula_scope_mono _ (by decide : 2≤4) (by decide : 2≤3) (staticFormula_scoped .decision)
  · cases v <;> simp [flag,liveFlags,formulaScoped,termScoped,bit,lt,all,imp,
        NativeFormula.and,NativeFormula.not,dynState,dynBase,dynRankSize,dynRowSize,
        dynOutBase,dynCellBase,dynHeadBase,dynQ,dynB,dynN,dynT,dynK,free,add,mul,zero,
        one,succ,numeral,natTerm_scoped]

#print axioms marker_from_bits
#print axioms firstRecord_sound
#print axioms firstRecord_complete
#print axioms standard_firstRecord_functional
#print axioms firstRecord_scoped
#print axioms state_bit_of_decoded
#print axioms flag_eval
#print axioms liveFlags_eval
#print axioms packed_flags_exact
#print axioms common_state
#print axioms genuine_first_unique
end
end PaperI.TerminalFormula
