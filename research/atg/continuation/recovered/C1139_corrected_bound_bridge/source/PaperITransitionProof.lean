import PaperIDynamicProof

set_option linter.unusedSimpArgs false
namespace PaperI.TransitionProof
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof

def traceStrings (E W F : Bits) : SEnv listModel :=
  fun j => if j=0 then E else if j=1 then W else F

def rawInputSymbol := dynInputSymbol (free 4) (free 5) 0
def inputEnv (q b n T h a : Nat) : NEnv listModel := fun j =>
  if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then h else a

/-- Literal native marked input scan: the marker is not a data symbol. -/
theorem literal_input_symbol (q b T h a : Nat) (E W F : Bits) (hh : h≤F.length+1) :
    Eval listModel (inputEnv q b F.length T h a) (traceStrings E W (mark F)) rawInputSymbol
    ↔ a=inputSymbol F h := by
  simp [rawInputSymbol,dynInputSymbol,dynN,inputEnv,traceStrings,Eval,evalTerm,listModel,free,eq,zero,one,succ,
    add,NativeFormula.and,NativeFormula.or,NativeFormula.not,lt,numeral,existsN,push,bit,eval_natTerm_expanded,
    Nat.lt_iff_le_and_ne]
  unfold inputSymbol
  by_cases h0 : h=0
  · subst h; simp
  · by_cases he : h=F.length+1
    · subst h; simp [show ¬ F.length+1≤F.length by omega]
      omega
    · have hb : h≤F.length := by omega
      have hj : h-1<F.length := by omega
      have hbit := mark_getD_data (w:=F) (i:=h-1) hj
      simp only [List.getD_eq_getElem?_getD] at hbit
      simp [h0,he,hb]
      constructor
      · rintro ⟨j,hjle,hjne,hhe,hv⟩
        have hj' : j=h-1 := by omega
        subst j
        rw [hbit] at hv
        cases hs : F[h-1]?.getD false <;> simp [hs,bitNat] at hv ⊢ <;> exact hv
      · intro ha
        refine ⟨h-1,by omega,by omega,by omega,?_⟩
        rw [hbit]
        cases hs : F[h-1]?.getD false <;> simp [hs,bitNat] at ha ⊢ <;> exact ha

def freezeFormula (k : Kind) : Formula :=
  (all (dynRowSize k) fun j=>imp (lt j (dynRowSize k))
    (sameBit (add (dynBase k (free 4)) j)
      (add (dynBase k (succ (free 4))) j) 1)) 0

/-- Exact literal terminal freeze clause in the old-language native syntax. -/
theorem literal_freeze_bits (k : Kind) (q n T i : Nat) (E W F : Bits) :
    Eval listModel (rowEnv q (width q) n T i) (traceStrings E W F) (freezeFormula k) ↔
    ∀ j<(wireCodec k q n T).size,
      W.getD (rowBase k q n T i+j) false=W.getD (rowBase k q n T (i+1)+j) false := by
  have hs : q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+
      (if k=.search then 2*(T+1) else 0)=(wireCodec k q n T).size := by
    rw [wireCodec_size]
    cases k <;> simp [tapes,outWidth] <;> omega
  have hnormal : Eval listModel (rowEnv q (width q) n T i) (traceStrings E W F) (freezeFormula k) ↔
      ∀ j≤(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+
      (if k=.search then 2*(T+1) else 0)),
      j≤(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+
      (if k=.search then 2*(T+1) else 0)) →
      ¬ j=(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+
      (if k=.search then 2*(T+1) else 0)) →
      (bitAt W (rowBaseN k q (width q) n T i+j) → bitAt W (rowBaseN k q (width q) n T (i+1)+j)) ∧
      (bitAt W (rowBaseN k q (width q) n T (i+1)+j) → bitAt W (rowBaseN k q (width q) n T i+j)) := by
    cases k <;> simp [freezeFormula,all,imp,lt,sameBit,iff,bit,NativeFormula.and,add,succ,one,free,push,
      Eval,evalTerm,listModel,rowEnv,traceStrings,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,
      dynQ,dynN,dynT,dynK,dynRankSize,dynB,dynBase,mul,numeral,zero,eval_natTerm_expanded,
      rowBaseN,bitAt,tapes,Nat.add_assoc]
  rw [hnormal,hs, rowBaseN_exact,rowBaseN_exact]
  constructor
  · intro h j hj
    have hh := h j (by omega) (by omega) (by omega)
    unfold bitAt at hh
    cases h0 : W.getD (rowBase k q n T i+j) false <;>
      cases h1 : W.getD (rowBase k q n T (i+1)+j) false <;> simp_all
  · intro h j hj hj' hne
    have hh := h j (by omega)
    simpa only [bitAt,hh] using (show (W.getD (rowBase k q n T (i+1)+j) false=true → W.getD (rowBase k q n T (i+1)+j) false=true) ∧ (W.getD (rowBase k q n T (i+1)+j) false=true → W.getD (rowBase k q n T (i+1)+j) false=true) from ⟨id,id⟩)

theorem literal_freeze_wire {k : Kind} {q n T i : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) (hi : i<T) (E F : Bits) :
    Eval listModel (rowEnv q (width q) n T i) (traceStrings E (packTrace k q n T R Z) F) (freezeFormula k) ↔
    Z.getD i dummyWire=Z.getD (i+1) dummyWire := by
  rw [literal_freeze_bits]
  constructor
  · intro h
    have h0 := row_good hg dummyWire (show i≤T by omega)
    have h1 := row_good hg dummyWire (show i+1≤T by omega)
    have he : (wireCodec k q n T).encode (Z.getD i dummyWire)=
      (wireCodec k q n T).encode (Z.getD (i+1) dummyWire) := by
      apply bits_eq_of_getD
      · rw [(wireCodec k q n T).encode_size _ h0,(wireCodec k q n T).encode_size _ h1]
      · intro j hj
        rw [(wireCodec k q n T).encode_size _ h0] at hj
        rw [← packed_row_bit hg dummyWire (show i≤T by omega) hj,
          ← packed_row_bit hg dummyWire (show i+1≤T by omega) hj]
        exact h j hj
    have hdec := ((wireCodec k q n T).exact_decode _ _).mpr ⟨h0,rfl⟩
    rw [he] at hdec
    have hdec' := ((wireCodec k q n T).exact_decode _ _).mpr ⟨h1,rfl⟩
    rw [hdec'] at hdec
    exact (Option.some.inj hdec).symm
  · intro he j hj
    rw [packed_row_bit hg dummyWire (show i≤T by omega) hj,
      packed_row_bit hg dummyWire (show i+1≤T by omega) hj,he]

def rawInitial (k : Kind) := dynInitial k 0

def InitialN (k : Kind) (q b n T : Nat) (W : Bits) : Prop :=
  let base:=rowBaseN k q b n T 0
  bitAt W base ∧ bitAt W (base+(q+2)) ∧
    (∀ j<tapes k, bitAt W (base+(q+2+(n+2)+j*(T+1))) ∧
      ∀ x≤T,PairAt W (base+(q+2+(n+2)+tapes k*(T+1)+2*(j*(T+1)+x))) 0) ∧
    (if k=.search then bitAt W (base+(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1))) else True)

theorem literal_initial_bits (k : Kind) (q b n T : Nat) (E W F : Bits) :
    Eval listModel (dynamicEnv q b n T) (traceStrings E W F) (rawInitial k) ↔
    InitialN k q b n T W := by
  cases k <;> simp [rawInitial,dynInitial,twoBitValue,Eval,evalTerm,listModel,
    dynamicEnv,traceStrings,all,free,eq,le,lt,bit,NativeFormula.and,NativeFormula.or,NativeFormula.not,
    imp,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,push,
    dynIn,dynState,dynHead,dynCell,dynOutLen,dynBase,dynRowSize,dynOutBase,dynCellBase,
    dynHeadBase,dynT,dynB,dynN,dynQ,dynK,dynRankSize,bitAt,InitialN,PairAt,rowBaseN,
    tapes,Nat.lt_iff_le_and_ne,and_imp,Nat.add_assoc]

def InitialWire (k : Kind) (T : Nat) (z : WireRow) : Prop :=
  bitAt z.state 0 ∧ bitAt z.inputHead 0 ∧
    (∀ j<tapes k, bitAt (z.workHeads.getD j []) 0 ∧
      ∀ x≤T,PairAt ((z.workCells.getD j []).getD x []) 0 0) ∧
    (if k=.search then bitAt z.outLength 0 else True)

theorem packed_initial_wire {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) (E F : Bits) :
    Eval listModel (dynamicEnv q (width q) n T) (traceStrings E (packTrace k q n T R Z) F) (rawInitial k) ↔
    InitialWire k T (Z.getD 0 dummyWire) := by
  rw [literal_initial_bits]
  unfold InitialN InitialWire
  rw [rowBaseN_exact]
  let base:=rowBase k q n T 0
  let W:=packTrace k q n T R Z
  let z:=Z.getD 0 dummyWire
  have hs : bitAt W base ↔ bitAt z.state 0 := by
    unfold bitAt
    simpa [W,base,z] using packed_state_bit hg (i:=0) (s:=0) (by omega) (by omega)
  have hi : bitAt W (base+(q+2)) ↔ bitAt z.inputHead 0 := by
    unfold bitAt
    simpa [W,base,z,stateWidth] using packed_input_bit hg (i:=0) (s:=0) (by omega) (by omega)
  have hh : ∀ j<tapes k,bitAt W (base+(q+2+(n+2)+j*(T+1))) ↔ bitAt (z.workHeads.getD j []) 0 := by
    intro j hj
    unfold bitAt
    simpa [W,base,z,headBase,stateWidth,inWidth] using packed_head_bit hg (i:=0) (x:=0) (by omega) hj (by omega)
  have hc : ∀ j<tapes k,∀ x≤T,PairAt W (base+(q+2+(n+2)+tapes k*(T+1)+2*(j*(T+1)+x))) 0 ↔
      PairAt ((z.workCells.getD j []).getD x []) 0 0 := by
    intro j hj x hx
    apply pairAt_transport
    · simpa [W,base,z,cellBase,headBase,stateWidth,inWidth,headWidth,Nat.add_assoc] using
        packed_cell_bit hg (i:=0) (by omega) hj hx (show 0<2 by decide)
    · simpa [W,base,z,cellBase,headBase,stateWidth,inWidth,headWidth,Nat.add_assoc] using
        packed_cell_bit hg (i:=0) (by omega) hj hx (show 1<2 by decide)
  have hwork : (∀ j<tapes k, bitAt W (base+(q+2+(n+2)+j*(T+1))) ∧
      ∀ x≤T,PairAt W (base+(q+2+(n+2)+tapes k*(T+1)+2*(j*(T+1)+x))) 0) ↔
      (∀ j<tapes k, bitAt (z.workHeads.getD j []) 0 ∧
      ∀ x≤T,PairAt ((z.workCells.getD j []).getD x []) 0 0) := by
    constructor
    · intro h j hj
      exact ⟨(hh j hj).mp (h j hj).1,fun x hx=>(hc j hj x hx).mp ((h j hj).2 x hx)⟩
    · intro h j hj
      exact ⟨(hh j hj).mpr (h j hj).1,fun x hx=>(hc j hj x hx).mpr ((h j hj).2 x hx)⟩
  change (bitAt W base ∧ bitAt W (base+(q+2)) ∧ _ ∧ _) ↔
    (bitAt z.state 0 ∧ bitAt z.inputHead 0 ∧ _ ∧ _)
  rw [hs,hi,hwork]
  cases k with
  | decision => rfl
  | search =>
    have ho : bitAt W (base+(q+2+(n+2)+tapes .search*(T+1)+(2*tapes .search)*(T+1))) ↔
      bitAt z.outLength 0 := by
      unfold bitAt
      simpa [W,base,z,outBase,cellBase,headBase,stateWidth,inWidth,headWidth,cellWidth,tapes,Nat.add_assoc,
        ← Nat.mul_assoc,Nat.mul_comm (T+1) 2] using packed_outLen_bit hg (i:=0) (x:=0) (by omega) (by omega)
    simp only [if_true]
    change (bitAt z.state 0 ∧ bitAt z.inputHead 0 ∧ _ ∧ bitAt W (base+(q+2+(n+2)+tapes .search*(T+1)+(2*tapes .search)*(T+1)))) ↔ (bitAt z.state 0 ∧ bitAt z.inputHead 0 ∧ _ ∧ bitAt z.outLength 0)
    rw [ho]

def rawStep (k : Kind) := dynStep k (free 4) 0

/-- The actual unexpanded live formula, evaluated with the uniquely selected
state in the newest binder. -/
def LiveAt (k : Kind) (q b n T i s : Nat) (E W F : Bits) : Prop :=
  Eval listModel (push s (rowEnv q b n T i)) (traceStrings E W F)
    (dynLiveStep k (free 4) (fun d=>.var (d-1)) 1)

def FreezeN (k : Kind) (q b n T i : Nat) (W : Bits) : Prop :=
  ∀ j<(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+
      (if k=.search then 2*(T+1) else 0)),
    bitAt W (rowBaseN k q b n T i+j) ↔ bitAt W (rowBaseN k q b n T (i+1)+j)

theorem literal_step_split (k : Kind) (q b n T i : Nat) (E W F : Bits) :
    Eval listModel (rowEnv q b n T i) (traceStrings E W F) (rawStep k) ↔
    ∃ s≤q+1,bitAt W (rowBaseN k q b n T i+s) ∧
      (s<q → LiveAt k q b n T i s E W F) ∧
      (q≤s → FreezeN k q b n T i W) := by
  have hn : Eval listModel (rowEnv q b n T i) (traceStrings E W F) (rawStep k) ↔
    ∃ s≤q+1,bitAt W (rowBaseN k q b n T i+s) ∧
      ((s≤q ∧ s≠q) → LiveAt k q b n T i s E W F) ∧
      (q≤s → ∀ j≤(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+
        (if k=.search then 2*(T+1) else 0)),
        (j≤(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+
        (if k=.search then 2*(T+1) else 0)) ∧
        j≠(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+
        (if k=.search then 2*(T+1) else 0))) →
        (bitAt W (rowBaseN k q b n T i+j) → bitAt W (rowBaseN k q b n T (i+1)+j)) ∧
        (bitAt W (rowBaseN k q b n T (i+1)+j) → bitAt W (rowBaseN k q b n T i+j))) := by
    cases k <;> simp [rawStep,dynStep,existsN,NativeFormula.and,imp,lt,le,eq,Eval,evalTerm,
      listModel,rowEnv,traceStrings,bit,free,push,dynQ,succ,add,one,dynState,dynBase,dynRankSize,dynB,
      dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynN,dynK,dynT,mul,numeral,zero,
      eval_natTerm_expanded,tapes,all,sameBit,iff,bitAt,rowBaseN,Nat.add_assoc,LiveAt,
      if_pos rfl,if_false,show Kind.decision≠Kind.search by decide,
      Nat.reduceAdd,Nat.reduceSub,Nat.reduceEqDiff,Bool.false_eq_true,and_imp]
  rw [hn]
  constructor
  · rintro ⟨s,hs,hbit,hl,hf⟩
    exact ⟨s,hs,hbit,fun h=>hl ⟨by omega,by omega⟩,fun h j hj=>⟨
      (hf h j (by omega) ⟨by omega,by omega⟩).1,
      (hf h j (by omega) ⟨by omega,by omega⟩).2⟩⟩
  · rintro ⟨s,hs,hbit,hl,hf⟩
    exact ⟨s,hs,hbit,fun h=>hl (by omega),fun h j _ hj=>⟨
      (hf h j (by omega)).mp,(hf h j (by omega)).mpr⟩⟩

theorem freezeN_equals_formula (k : Kind) (q n T i : Nat) (E W F : Bits) :
    FreezeN k q (width q) n T i W ↔
      Eval listModel (rowEnv q (width q) n T i) (traceStrings E W F) (freezeFormula k) := by
  rw [literal_freeze_bits]
  have hs : q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+
      (if k=.search then 2*(T+1) else 0)=(wireCodec k q n T).size := by
    rw [wireCodec_size]
    cases k <;> simp [tapes,outWidth] <;> omega
  unfold FreezeN
  rw [hs,rowBaseN_exact,rowBaseN_exact]
  constructor
  · intro h j hj
    have hh := h j hj
    unfold bitAt at hh
    cases h0 : W.getD (rowBase k q n T i+j) false <;>
      cases h1 : W.getD (rowBase k q n T (i+1)+j) false <;> simp_all
  · intro h j hj
    simp only [bitAt,h j hj]

/-- Actual terminal branch, with the state row exactly encoded one-hot;
no assumption of the adjacent transition itself. -/
theorem literal_terminal_step_wire {k : Kind} {q n T i s : Nat}
    {R : List Bits} {Z : List WireRow} (hg : (packedCodec k q n T).good (R,Z))
    (ht : i<T) (hs : q≤s) (hb : s≤q+1)
    (he : (Z.getD i dummyWire).state=oneHot (q+2) s) (E F : Bits) :
    Eval listModel (rowEnv q (width q) n T i) (traceStrings E (packTrace k q n T R Z) F) (rawStep k) ↔
    Z.getD i dummyWire=Z.getD (i+1) dummyWire := by
  rw [literal_step_split]
  have hstate : ∀ v≤q+1, bitAt (packTrace k q n T R Z) (rowBaseN k q (width q) n T i+v) ↔ v=s := by
    intro v hv
    unfold bitAt
    rw [rowBaseN_exact,packed_state_bit hg (show i≤T by omega) hv,he,oneHot_get (by omega)]
    simp
  constructor
  · rintro ⟨v,hv,hbit,_,hf⟩
    have hvs := (hstate v hv).mp hbit
    subst v
    exact (literal_freeze_wire hg ht E F).mp ((freezeN_equals_formula k q n T i E _ F).mp (hf hs))
  · intro h
    exact ⟨s,hb,(hstate s hb).mpr rfl,fun hn=>False.elim (by omega),
      fun _=>(freezeN_equals_formula k q n T i E _ F).mpr ((literal_freeze_wire hg ht E F).mpr h)⟩

/-- Actual terminal machine step (not merely equality of bit fields). -/
theorem literal_terminal_step_config {k : Kind} {C : Code} {F : Bits} {T i : Nat}
    {R : List Bits} {Z : List WireRow} {c c' : Config}
    (hg : (packedCodec k C.q F.length T).good (R,Z)) (ht : i<T)
    (h0 : Inv k (some C) F T i c) (h1 : Inv k (some C) F T (i+1) c')
    (hd0 : k=.decision → c.output=[]) (hd1 : k=.decision → c'.output=[])
    (hc : Z.getD i dummyWire=encodeWire k C.q F.length T c)
    (hc' : Z.getD (i+1) dummyWire=encodeWire k C.q F.length T c')
    (hs : C.q≤c.state) (E : Bits) :
    Eval listModel (rowEnv C.q (width C.q) F.length T i)
      (traceStrings E (packTrace k C.q F.length T R Z) (mark F)) (rawStep k) ↔
      c'=step k (some C) F c := by
  rw [literal_terminal_step_wire hg ht hs (show c.state≤C.q+1 from h0.1) (by rw [hc];rfl),
    hc,hc',terminal_frozen hs]
  constructor
  · intro he
    have hd := decodeWire_encode h0 (show i≤T by omega) hd0
    change decodeWire k C.q F.length T (encodeWire k C.q F.length T c)=some c at hd
    rw [he] at hd
    have hd' := decodeWire_encode h1 (show i+1≤T by omega) hd1
    change decodeWire k C.q F.length T (encodeWire k C.q F.length T c')=some c' at hd'
    rw [hd'] at hd
    exact Option.some.inj hd
  · intro he;rw [he]

theorem decodeTrit_canonical {w : Bits} {a : Nat}
    (h : decodeTrit w=some a) : a<3 ∧ w=beBits 2 a := by
  unfold decodeTrit at h
  split at h
  · rename_i hg
    have hh : w.length=2 ∧ beValue w<3 := by simpa using hg
    have hl : w.length=2 := by exact hh.1
    have ha : a=beValue w := (Option.some.inj h).symm
    have hbound : beValue w<3 := by exact hh.2
    refine ⟨by omega,?_⟩
    apply beValue_injective
    · simp [hl,beBits_length]
    · rw [beBits_value 2 a (by omega),ha]
  · contradiction

theorem decodeList_canonical {α β : Type} {dec : α→Option β} {enc : β→α}
    (h : ∀ a b,dec a=some b→a=enc b) {xs : List α} {ys : List β}
    (hd : decodeList dec xs=some ys) : xs=ys.map enc := by
  induction xs generalizing ys with
  | nil =>
    simp [decodeList] at hd
    subst ys;rfl
  | cons x xs ih =>
    cases hx : dec x with
    | none => simp [decodeList,hx] at hd
    | some y =>
      cases hxs : decodeList dec xs with
      | none => simp [decodeList,hx,hxs] at hd
      | some zs =>
        have he : y::zs=ys := by simpa [decodeList,hx,hxs] using hd
        subst ys
        simp [h x y hx,ih hxs]

theorem decodeHot_canonical (T : Nat) {w : Bits} {a : Nat}
    (h : decodeHot T w=some a) : w=oneHot T a :=
  (decodeHot_exact.mp h).2

theorem decodeWire_canonical {k : Kind} {q n T : Nat} {z : WireRow} {c : Config}
    (hd : decodeWire k q n T z=some c) : z=encodeWire k q n T c := by
  cases hs : decodeHot (q+2) z.state with
  | none => simp [decodeWire,hs] at hd
  | some s =>
    cases hh : decodeHot (n+2) z.inputHead with
    | none => simp [decodeWire,hs,hh] at hd
    | some h =>
      cases hw : decodeList (decodeHot (T+1)) z.workHeads with
      | none => simp [decodeWire,hs,hh,hw] at hd
      | some wh =>
        cases hc : decodeList (decodeList decodeTrit) z.workCells with
        | none => simp [decodeWire,hs,hh,hw,hc] at hd
        | some wc =>
          have hstate := decodeHot_canonical _ hs
          have hin := decodeHot_canonical _ hh
          have hheads := decodeList_canonical (fun _ _ h=>decodeHot_canonical _ h) hw
          have hcells := decodeList_canonical (fun _ _ h=>decodeList_canonical (fun _ _ h'=>(decodeTrit_canonical h').2) h) hc
          cases k with
          | decision =>
            simp [decodeWire,hs,hh,hw,hc] at hd
            obtain ⟨_,he,he',hcfg⟩ := hd
            cases z
            simp only [encodeWire,show Kind.decision≠Kind.search by decide,if_false]
            congr <;> first | exact hstate | exact hin | exact hheads | exact hcells | exact he.1 | exact he.2
          | search =>
            cases hl : decodeHot (T+1) z.outLength with
            | none => simp [decodeWire,hs,hh,hw,hc,hl] at hd
            | some l =>
              simp [decodeWire,hs,hh,hw,hc,hl] at hd
              obtain ⟨_,hlen,hpad,hcfg⟩ := hd
              have hll := (decodeHot_exact.mp hl).1
              have hlen' : (z.outBits.take l).length=l := by rw [List.length_take,hlen.1,Nat.min_eq_left (by omega : l≤T+1)]
              have hhot := decodeHot_canonical _ hl
              cases z
              simp only [encodeWire,if_pos rfl,hlen']
              congr <;> first | exact hstate | exact hin | exact hheads | exact hcells | exact hhot | exact hlen.2

theorem getD_map_in {α β : Type} (f : α→β) (xs : List α) (a : α) (b : β)
    {j : Nat} (hj : j<xs.length) : (xs.map f).getD j b=f (xs.getD j a) := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hj]

theorem hotAt_oneHot {m v a : Nat} (h : HotAt (oneHot (m+1) a) 0 m v) : v=a := by
  have hv := h.1
  have hd := (h.2 v hv).2 rfl
  unfold bitAt at hd
  rw [Nat.zero_add,oneHot_get (by omega)] at hd
  exact of_decide_eq_true hd

theorem pairAt_beBits_zero {a : Nat} (ha : a<3) :
    PairAt (beBits 2 a) 0 0 ↔ a=0 := by
  rw [pairAt_decode (beBits_length 2 a),decodeTrit_encode a ha]
  simp [eq_comm]

theorem encoded_shape_inv {k : Kind} {C : Code} {F : Bits} {T i : Nat} {c : Config}
    (hg : (wireCodec k C.q F.length T).good (encodeWire k C.q F.length T c))
    (hs : WireShape k C.q F.length T i (encodeWire k C.q F.length T c))
    (hd : decodeWire k C.q F.length T (encodeWire k C.q F.length T c)=some c) :
    Inv k (some C) F T i c ∧ (k=.decision → c.output=[]) := by
  obtain ⟨⟨s,hstate⟩,⟨h,hin⟩,hwork,hout⟩ := hs
  have hs' : s=c.state := hotAt_oneHot hstate
  have hh' : h=c.inputHead := hotAt_oneHot hin
  have hlen := (wireCodec_good k C.q F.length T _).mp hg
  have whlen : c.workHeads.length=tapes k := by simpa [encodeWire] using hlen.2.2.1
  have wclen : c.workCells.length=tapes k := by simpa [encodeWire] using hlen.2.2.2.2.1
  have whe : ∀ j<tapes k,(c.workHeads.getD j 0)≤i := by
    intro j hj
    obtain ⟨v,hv,hhot⟩ := (hwork j hj).1
    change HotAt ((c.workHeads.map (oneHot (T+1))).getD j []) 0 T v at hhot
    rw [getD_map_in _ _ 0 [] (by omega)] at hhot
    rw [hotAt_oneHot hhot] at hv
    exact hv
  have wcb : ∀ xs∈c.workCells,xs.length=T+1 := by
    intro xs hxs
    have hm : xs.map (beBits 2)∈(c.workCells.map (fun xs=>xs.map (beBits 2))) := List.mem_map.mpr ⟨xs,hxs,rfl⟩
    have hv := hlen.2.2.2.2.2.1 _ hm
    simpa using hv.1
  have trit : ∀ xs∈c.workCells, ∀ a∈xs,a<3 := by
    -- The decoder returns the *actual* decoded values; a truncated
    -- beBits encoding alone need not constrain the supplied naturals.
    cases hwh : decodeList (decodeHot (T+1)) (encodeWire k C.q F.length T c).workHeads with
    | none => simp [decodeWire,hwh] at hd
    | some wh =>
      cases hdecoded : decodeList (decodeList decodeTrit) (encodeWire k C.q F.length T c).workCells with
      | none =>
        simp [decodeWire,hwh,hdecoded] at hd
      | some wc =>
        -- Recover wc from the successful full decoder, without requiring
        -- any assumption that the given c is already invariant.
        have hsd : decodeHot (C.q+2) (encodeWire k C.q F.length T c).state=some s := (hotAt_decode hlen.1).mp hstate
        have hid : decodeHot (F.length+2) (encodeWire k C.q F.length T c).inputHead=some h := (hotAt_decode hlen.2.1).mp hin
        have heq : wc=c.workCells := by
          cases k with
          | decision =>
            simp [decodeWire,hsd,hid,hwh,hdecoded] at hd
            exact congrArg Config.workCells hd.2.2
          | search =>
            cases hlo : decodeHot (T+1) (encodeWire .search C.q F.length T c).outLength with
            | none => simp [decodeWire,hsd,hid,hwh,hdecoded,hlo] at hd
            | some l =>
              simp [decodeWire,hsd,hid,hwh,hdecoded,hlo] at hd
              exact congrArg Config.workCells hd.2.2
        intro xs hxs a ha
        subst wc
        obtain ⟨j,hj⟩:=List.mem_iff_getElem?.mp hxs
        have hjl : j<c.workCells.length := (List.getElem?_eq_some_iff.mp hj).choose
        have hdz := decodeList_nth hdecoded [] [] (show j<(encodeWire k C.q F.length T c).workCells.length by simpa [encodeWire] using hjl)
        have hjval : c.workCells.getD j []=xs := by simp [List.getD_eq_getElem?_getD,hj]
        rw [hjval] at hdz
        obtain ⟨x,hx⟩:=List.mem_iff_getElem?.mp ha
        have hxl : x<xs.length := (List.getElem?_eq_some_iff.mp hx).choose
        have hdlen := decodeList_length hdz
        have hdtrit := decodeList_nth hdz [] 0 (show x<((encodeWire k C.q F.length T c).workCells.getD j []).length by omega)
        have hxval : xs.getD x 0=a := by simp [List.getD_eq_getElem?_getD,hx]
        rw [hxval] at hdtrit
        exact (decodeTrit_canonical hdtrit).1
  have ho : c.output.length≤i ∧ (k=.decision → c.output=[]) := by
    cases k with
    | decision =>
      have he : c.output=[] := by
        have hsd : decodeHot (C.q+2) (encodeWire .decision C.q F.length T c).state=some s := (hotAt_decode hlen.1).mp hstate
        have hid : decodeHot (F.length+2) (encodeWire .decision C.q F.length T c).inputHead=some h := (hotAt_decode hlen.2.1).mp hin
        cases hw : decodeList (decodeHot (T+1)) (encodeWire .decision C.q F.length T c).workHeads with
        | none => simp [decodeWire,hsd,hid,hw] at hd
        | some wh =>
          cases hc : decodeList (decodeList decodeTrit) (encodeWire .decision C.q F.length T c).workCells with
          | none => simp [decodeWire,hsd,hid,hw,hc] at hd
          | some wc =>
            simp [decodeWire,hsd,hid,hw,hc] at hd
            exact (congrArg Config.output hd.2.2).symm
      simp [he]
    | search =>
      obtain ⟨l,hl,hhot,hpad⟩ := hout
      have hh : l=c.output.length := hotAt_oneHot hhot
      exact ⟨by omega,fun he=>by cases he⟩
  refine ⟨⟨by exact hs' ▸ hstate.1,by exact hh' ▸ hin.1,whlen,?_,wclen,fun xs hxs=>⟨wcb xs hxs,trit xs hxs⟩,ho.1⟩,ho.2⟩
  intro a ha
  obtain ⟨j,hj⟩:=List.mem_iff_getElem?.mp ha
  have hj' : j<c.workHeads.length := (List.getElem?_eq_some_iff.mp hj).choose
  have he : c.workHeads.getD j 0=a := by simp [List.getD_eq_getElem?_getD,hj]
  rw [← he]
  exact whe j (by omega)

/-- Shape validity alone constructs an actual invariant row, including
canonical encoding, and decision output is empty. -/
theorem wire_shape_canonical {k : Kind} {C : Code} {F : Bits} {T i : Nat} {z : WireRow}
    (hg : (wireCodec k C.q F.length T).good z) (hs : WireShape k C.q F.length T i z) :
    ∃ c, decodeWire k C.q F.length T z=some c ∧
      z=encodeWire k C.q F.length T c ∧ Inv k (some C) F T i c ∧
      (k=.decision → c.output=[]) := by
  obtain ⟨c,hd⟩ := wireShape_decode_exists hg hs
  have he := decodeWire_canonical hd
  refine ⟨c,hd,he,?_⟩
  rw [he] at hg hs hd
  exact encoded_shape_inv hg hs hd

theorem wire_shape_terminal_actual {k : Kind} {C : Code} {F : Bits} {T i : Nat}
    {R : List Bits} {Z : List WireRow} (hg : (packedCodec k C.q F.length T).good (R,Z))
    (ht : i<T)
    (h0 : WireShape k C.q F.length T i (Z.getD i dummyWire))
    (h1 : WireShape k C.q F.length T (i+1) (Z.getD (i+1) dummyWire))
    (E : Bits) :
    ∃ c c', decodeWire k C.q F.length T (Z.getD i dummyWire)=some c ∧
      decodeWire k C.q F.length T (Z.getD (i+1) dummyWire)=some c' ∧
      (C.q≤c.state →
      (Eval listModel (rowEnv C.q (width C.q) F.length T i)
          (traceStrings E (packTrace k C.q F.length T R Z) (mark F)) (rawStep k) ↔
        c'=step k (some C) F c)) := by
  obtain ⟨c,hd,henc,hinv,ho⟩ := wire_shape_canonical (row_good hg dummyWire (show i≤T by omega)) h0
  obtain ⟨c',hd',henc',hinv',ho'⟩ := wire_shape_canonical (row_good hg dummyWire (show i+1≤T by omega)) h1
  exact ⟨c,c',hd,hd',fun hs=>literal_terminal_step_config hg ht hinv hinv' ho ho' henc henc' hs E⟩

theorem initial_wire_config {k : Kind} {C : Code} {E F : Bits} {T : Nat} {c : Config}
    (hp : parseMarked k E=some C) (hi : Inv k (some C) F T 0 c) :
    InitialWire k T (encodeWire k C.q F.length T c) ↔ c=initial k (some C) T := by
  obtain ⟨hs,hin,hhlen,hhb,hclen,hcv,ho⟩ := hi
  have hstate : bitAt (encodeWire k C.q F.length T c).state 0 ↔ c.state=0 := by
    unfold bitAt
    change (oneHot (C.q+2) c.state).getD 0 false=true ↔ _
    rw [oneHot_get (by omega)]; simp [eq_comm]
  have hinput : bitAt (encodeWire k C.q F.length T c).inputHead 0 ↔ c.inputHead=0 := by
    unfold bitAt
    change (oneHot (F.length+2) c.inputHead).getD 0 false=true ↔ _
    rw [oneHot_get (by omega)]; simp [eq_comm]
  have hheads : c.workHeads=List.replicate (tapes k) 0 := List.eq_replicate_iff.mpr
    ⟨hhlen,fun h hm=>by have := hhb h hm;omega⟩
  have hout : c.output=[] := List.eq_nil_of_length_eq_zero (by omega)
  have hcells : ∀ j<tapes k,∀ x≤T,
      PairAt (((encodeWire k C.q F.length T c).workCells.getD j []).getD x []) 0 0 ↔
      (c.workCells.getD j []).getD x 0=0 := by
    intro j hj x hx
    have hj' : j<c.workCells.length := by omega
    have hval := hcv (c.workCells.getD j []) (getD_mem hj')
    have hx' : x<(c.workCells.getD j []).length := by have := hval.1;omega
    change PairAt (((c.workCells.map (fun xs=>xs.map (beBits 2))).getD j []).getD x []) 0 0 ↔ _
    rw [getD_map_in _ _ [] [] hj',getD_map_in _ _ 0 [] hx']
    exact pairAt_beBits_zero (hval.2 _ (getD_mem hx'))
  have hheadbit : ∀ j<tapes k,bitAt ((encodeWire k C.q F.length T c).workHeads.getD j []) 0 := by
    intro j hj
    unfold bitAt
    change ((c.workHeads.map (oneHot (T+1))).getD j []).getD 0 false=true
    rw [getD_map_in _ _ 0 [] (by omega),hheads]
    simp [List.getD_eq_getElem?_getD,List.getElem?_replicate,hj,oneHot,List.getElem?_map,List.getElem?_range]
  have houtbit : (if k=.search then bitAt (encodeWire k C.q F.length T c).outLength 0 else True) := by
    cases k
    · simp [encodeWire,hout,bitAt,oneHot,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range]
    · trivial
  constructor
  · rintro ⟨h0,h1,hw,_⟩
    have hcell : c.workCells=List.replicate (tapes k) (List.replicate (T+1) 0) := by
      apply List.eq_replicate_iff.mpr
      refine ⟨hclen,?_⟩
      intro xs hxs
      apply List.eq_replicate_iff.mpr
      refine ⟨(hcv xs hxs).1,?_⟩
      intro a ha
      obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hxs
      obtain ⟨x,hx⟩ := List.mem_iff_getElem?.mp ha
      have hj' := (List.getElem?_eq_some_iff.mp hj).choose
      have hx' := (List.getElem?_eq_some_iff.mp hx).choose
      have hzero := (hcells j (by omega) x (by have := (hcv xs hxs).1;omega)).mp
        ((hw j (by omega)).2 x (by have := (hcv xs hxs).1;omega))
      simpa [List.getD_eq_getElem?_getD,hj,hx] using hzero
    have h0' := hstate.mp h0
    have h1' := hinput.mp h1
    have hinit := legal_initial_live (T:=T) hp
    cases c
    simp_all [initial,codeQ]
  · intro he
    have h0 : c.state=0 := by rw [he];exact legal_initial_live hp
    have h1 : c.inputHead=0 := by rw [he];rfl
    refine ⟨hstate.mpr h0,hinput.mpr h1,?_,houtbit⟩
    intro j hj
    refine ⟨hheadbit j hj,?_⟩
    intro x hx
    apply (hcells j hj x hx).mpr
    rw [he]
    simp [initial,List.getD_eq_getElem?_getD,List.getElem?_replicate,hj,show x<T+1 by omega]

theorem literal_initial_actual {k : Kind} {C : Code} {E F : Bits} {T : Nat}
    {R : List Bits} {Z : List WireRow} (hg : (packedCodec k C.q F.length T).good (R,Z))
    (hp : parseMarked k E=some C) (hs : WireShape k C.q F.length T 0 (Z.getD 0 dummyWire)) :
    Eval listModel (dynamicEnv C.q (width C.q) F.length T)
      (traceStrings E (packTrace k C.q F.length T R Z) (mark F)) (rawInitial k) ↔
    decodeWire k C.q F.length T (Z.getD 0 dummyWire)=some (initial k (some C) T) := by
  rw [packed_initial_wire hg]
  obtain ⟨c,hd,he,hi,ho⟩ := wire_shape_canonical (row_good hg dummyWire (show 0≤T by omega)) hs
  rw [hd]
  change InitialWire k T (Z.getD 0 dummyWire) ↔ some c=some (initial k (some C) T)
  rw [he,initial_wire_config hp hi,Option.some.injEq]

def stepEnv (q b n T i r old : Nat) : NEnv listModel := fun j=>
  if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then i else if j=5 then r else old

def codeRowN (k : Kind) (q b r : Nat) := q+1+r*(b+2*fields k)
def actionN (k : Kind) (q b r j : Nat) := codeRowN k q b r+(b+2*j)
def inputAtN (k : Kind) (q b n T i h : Nat) := rowBaseN k q b n T i+(q+2+h)
def headAtN (k : Kind) (q b n T i j h : Nat) := rowBaseN k q b n T i+(q+2+(n+2)+j*(T+1)+h)
def cellAtN (k : Kind) (q b n T i j x : Nat) := rowBaseN k q b n T i+(q+2+(n+2)+tapes k*(T+1)+2*(j*(T+1)+x))
def outLenAtN (k : Kind) (q b n T i l : Nat) :=
  rowBaseN k q b n T i+(q+2+(n+2)+tapes k*(T+1)+(2*tapes k)*(T+1)+l)
def outBitAtN (k : Kind) (q b n T i j : Nat) := outLenAtN k q b n T i (T+1+j)

def nextInputFormula (k : Kind) := dynNextInput k (free 4) (free 5) (free 6) 0

theorem literal_next_input_bits (k : Kind) (q b n T i r old : Nat) (E W F : Bits)
    (ho : old≤n+1) :
    Eval listModel (stepEnv q b n T i r old) (traceStrings E W F) (nextInputFormula k) ↔
    ∃ a≤2,PairAt E (actionN k q b r (tapes k)) a ∧
      bitAt W (inputAtN k q b n T (i+1) (moveInput n old a)) := by
  have hnorm : Eval listModel (stepEnv q b n T i r old) (traceStrings E W F) (nextInputFormula k) ↔
    ∃ a≤2,PairAt E (actionN k q b r (tapes k)) a ∧
      ∃ new≤n+1,bitAt W (inputAtN k q b n T (i+1) new) ∧
      Eval listModel (moveEnv old new a (n+1)) (fun _=>[]) inputMoveFormula := by
    cases k <;> simp [nextInputFormula,dynNextInput,existsN,twoBitValue,inputMoveRelation,leftMove,inputMoveFormula,
      Eval,evalTerm,listModel,stepEnv,traceStrings,free,eq,le,lt,bit,NativeFormula.and,NativeFormula.or,NativeFormula.not,
      imp,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,push,dynAction,dynCodeRow,dynK,dynFields,dynIn,
      dynBase,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynT,dynB,dynN,dynQ,dynRankSize,bitAt,
      PairAt,actionN,codeRowN,inputAtN,rowBaseN,moveEnv,tapes,fields,Nat.add_assoc]
  rw [hnorm]
  constructor
  · rintro ⟨a,ha,hpair,new,hn,hbit,hm⟩
    have he := (inputMoveFormula_exact old new a n (by omega) ho).mp hm
    exact ⟨a,ha,hpair,he ▸ hbit⟩
  · rintro ⟨a,ha,hpair,hbit⟩
    refine ⟨a,ha,hpair,moveInput n old a,?_,hbit,(inputMoveFormula_exact old _ a n (by omega) ho).mpr rfl⟩
    unfold moveInput;exact Nat.min_le_left _ _

def nextStateFormula (k : Kind) := dynNextState k (free 4) (free 5) 0

theorem literal_next_state_bits (k : Kind) (q b n T i r : Nat) (E W F : Bits) :
    Eval listModel (stepEnv q b n T i r 0) (traceStrings E W F) (nextStateFormula k) ↔
    ∃ s≤q+1, bitAt W (rowBaseN k q b n T (i+1)+s) ∧
      ∀ j<b,bitAt E (codeRowN k q b r+j) ↔ bitAt W (s*b+j) := by
  cases k <;> simp [nextStateFormula,dynNextState,existsN,all,iff,imp,lt,Eval,evalTerm,listModel,stepEnv,
    traceStrings,free,eq,le,bit,NativeFormula.and,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,push,
    dynCodeRow,dynState,dynBase,dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynT,dynB,dynN,dynQ,dynK,
    dynRankSize,rankAddr,bitAt,codeRowN,rowBaseN,tapes,fields,Nat.add_assoc,Nat.lt_iff_le_and_ne,and_imp]
  all_goals constructor <;> rintro ⟨s,hs,hbit,hr⟩ <;> refine ⟨s,hs,hbit,?_⟩
  all_goals intro j hj hne
  all_goals first
    | exact Bool.eq_iff_iff.mpr ⟨(hr j hj hj hne).1,(hr j hj hj hne).2⟩
    | exact Bool.eq_iff_iff.mpr ⟨(hr j hj hne).1,(hr j hj hne).2⟩
    | exact ⟨(Bool.eq_iff_iff.mp (hr j hj hne)).mp,(Bool.eq_iff_iff.mp (hr j hj hne)).mpr⟩

theorem parsed_action_pair {k : Kind} {C : Code} {E : Bits} {r j a : Nat}
    (hp : parseMarked k E=some C) (hr : r<C.rows.length) (hj : j<fields k) :
    PairAt E (actionN k C.q (width C.q) r j) a ↔
    a=(C.rows.getD r (defaultRow C.q)).actions.getD j 0 := by
  obtain ⟨body,he,hq,hbody,hrows,hvalid⟩ := parseMarked_exact hp
  let o := r*rowWidth k C.q+(width C.q+2*j)
  have hr' : r<C.q*scans k := by have := (parseMarked_rows hp).1;omega
  have hbound : o+2≤body.length := by
    have hmul : (r+1)*rowWidth k C.q≤(C.q*scans k)*rowWidth k C.q :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hbody]
    unfold o rowWidth at *
    rw [Nat.add_mul,Nat.one_mul] at hmul
    omega
  have hz : ∀ t<2,E.getD (actionN k C.q (width C.q) r j+t) false=
      ((body.drop o).take 2).getD t false := by
    intro t ht
    rw [slice_bit _ _ _ _ ht,he]
    have heq : actionN k C.q (width C.q) r j+t=(List.replicate C.q true++[false]).length+(o+t) := by
      simp [actionN,codeRowN,o,rowWidth,Nat.add_assoc]
    rw [heq]
    have hdata : (List.replicate C.q true++[false]).length+(o+t)<
        (List.replicate C.q true++false::body).length := by simp;omega
    rw [mark_getD_data hdata]
    rw [show List.replicate C.q true++false::body=(List.replicate C.q true++[false])++body by simp]
    exact append_getD_right _ _ false _
  have hact : (C.rows.getD r (defaultRow C.q)).actions.getD j 0=beValue ((body.drop o).take 2) := by
    rw [hrows]
    have hm : (bodyRows k C.q body).getD r (defaultRow C.q)=rowFrom k C.q body r := by
      simp [bodyRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hr']
    rw [hm,action_slice k C.q body r j hj]
  have hlegal := (parseMarked_rows hp).2 _ (getD_mem (d:=defaultRow C.q) hr)
  have hlt : (C.rows.getD r (defaultRow C.q)).actions.getD j 0<3 :=
    hlegal.2.2 _ (getD_mem (by rw [hlegal.2.1];exact hj))
  have hpair := pairAt_transport
    (by simpa using hz 0 (by decide)) (hz 1 (by decide))
    (v:=a)
  rw [hpair,pairAt_decode (slice_length hbound)]
  simp [decodeTrit,slice_length hbound,← hact,hlt,eq_comm]
  intro _;exact hlt

theorem literal_next_input_actual {k : Kind} {C : Code} {E F : Bits} {T i r old : Nat}
    {R : List Bits} {Z : List WireRow} {c' : Config}
    (hp : parseMarked k E=some C) (hr : r<C.rows.length)
    (hg : (packedCodec k C.q F.length T).good (R,Z)) (ht : i<T)
    (ho : old≤F.length+1) (henc : Z.getD (i+1) dummyWire=encodeWire k C.q F.length T c')
    (hi : Inv k (some C) F T (i+1) c') :
    Eval listModel (stepEnv C.q (width C.q) F.length T i r old)
      (traceStrings E (packTrace k C.q F.length T R Z) (mark F)) (nextInputFormula k) ↔
    c'.inputHead=moveInput F.length old ((C.rows.getD r (defaultRow C.q)).actions.getD (tapes k) 0) := by
  rw [literal_next_input_bits _ _ _ _ _ _ _ _ _ _ _ ho]
  have hfield : tapes k<fields k := by cases k <;> decide
  have hpair := (parsed_action_pair (a:= (C.rows.getD r (defaultRow C.q)).actions.getD (tapes k) 0) hp hr hfield).mpr rfl
  have hlegal := (parseMarked_rows hp).2 _ (getD_mem (d:=defaultRow C.q) hr)
  have hact : (C.rows.getD r (defaultRow C.q)).actions.getD (tapes k) 0<3 :=
    hlegal.2.2 _ (getD_mem (by rw [hlegal.2.1]; exact hfield))
  have hbit : ∀ v≤F.length+1, bitAt (packTrace k C.q F.length T R Z)
      (inputAtN k C.q (width C.q) F.length T (i+1) v) ↔ v=c'.inputHead := by
    intro v hv
    unfold bitAt inputAtN
    rw [rowBaseN_exact,← show stateWidth C.q=C.q+2 from rfl,
      packed_input_bit hg (show i+1≤T by omega) hv,henc]
    change (oneHot (F.length+2) c'.inputHead).getD v false=true ↔ _
    rw [oneHot_get (by omega)];simp
  constructor
  · rintro ⟨a,ha,hp',hb⟩
    have he := (parsed_action_pair hp hr hfield).mp hp'
    subst a
    exact ((hbit _ (Nat.min_le_left _ _)).mp hb).symm
  · intro he
    exact ⟨_,by omega,hpair,(hbit _ (Nat.min_le_left _ _)).mpr he.symm⟩

theorem parsed_dest_bits {k : Kind} {C : Code} {E W : Bits} {R : List Bits} {r s : Nat}
    (hp : parseMarked k E=some C) (hr : r<C.rows.length)
    (hR : RankOK C.q (width C.q) R) (hpre : rankPrefix C.q (width C.q) W=some R)
    (hs : s≤C.q+1) :
    (∀ j<width C.q,bitAt E (codeRowN k C.q (width C.q) r+j) ↔ bitAt W (s*width C.q+j)) ↔
    s=(C.rows.getD r (defaultRow C.q)).dest := by
  obtain ⟨body,he,_,hbody,hrows,_⟩ := parseMarked_exact hp
  let o := r*rowWidth k C.q
  let A := (body.drop o).take (width C.q)
  have hr' : r<C.q*scans k := by have := (parseMarked_rows hp).1;omega
  have hbound : o+width C.q≤body.length := by
    have hmul : (r+1)*rowWidth k C.q≤(C.q*scans k)*rowWidth k C.q :=
      Nat.mul_le_mul_right _ (by omega)
    rw [hbody]
    unfold o rowWidth at *
    rw [Nat.add_mul,Nat.one_mul] at hmul
    omega
  have hz : ∀ j<width C.q,E.getD (codeRowN k C.q (width C.q) r+j) false=A.getD j false := by
    intro j hj
    rw [show A=(body.drop o).take (width C.q) from rfl,slice_bit _ _ _ _ hj,he]
    have heq : codeRowN k C.q (width C.q) r+j=(List.replicate C.q true++[false]).length+(o+j) := by
      simp [codeRowN,o,rowWidth,Nat.add_assoc]
    rw [heq]
    have hdata : (List.replicate C.q true++[false]).length+(o+j)<
        (List.replicate C.q true++false::body).length := by simp;omega
    rw [mark_getD_data hdata]
    rw [show List.replicate C.q true++false::body=(List.replicate C.q true++[false])++body by simp]
    exact append_getD_right _ _ false _
  have hdest : (C.rows.getD r (defaultRow C.q)).dest=beValue A := by
    rw [hrows]
    have hm : (bodyRows k C.q body).getD r (defaultRow C.q)=rowFrom k C.q body r := by
      simp [bodyRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hr']
    rw [hm,dest_slice k C.q body r]
  have hlen : A.length=width C.q := slice_length hbound
  have hrlen := hR.2.1 s (show s<C.q+2 by omega)
  constructor
  · intro h
    have heq : A=R.getD s [] := by
      apply bits_eq_of_getD (hlen.trans hrlen.1.symm)
      intro j hj
      rw [hlen] at hj
      have hh := h j hj
      unfold bitAt at hh
      rw [hz j hj,rankPrefix_read hpre (show s<C.q+2 by omega) hj] at hh
      exact Bool.eq_iff_iff.mpr hh
    rw [hdest,heq,hrlen.2]
  · intro h j hj
    have heq : A=R.getD s [] := by
      apply beValue_injective (hlen.trans hrlen.1.symm)
      rw [hrlen.2]
      exact (h.trans hdest).symm
    unfold bitAt
    rw [hz j hj,rankPrefix_read hpre (show s<C.q+2 by omega) hj,heq]

theorem literal_next_state_actual {k : Kind} {C : Code} {E F : Bits} {T i r : Nat}
    {R : List Bits} {Z : List WireRow} {c' : Config}
    (hp : parseMarked k E=some C) (hr : r<C.rows.length)
    (hg : (packedCodec k C.q F.length T).good (R,Z)) (ht : i<T)
    (hR : RankOK C.q (width C.q) R)
    (hpre : rankPrefix C.q (width C.q) (packTrace k C.q F.length T R Z)=some R)
    (henc : Z.getD (i+1) dummyWire=encodeWire k C.q F.length T c')
    (hi : Inv k (some C) F T (i+1) c') :
    Eval listModel (stepEnv C.q (width C.q) F.length T i r 0)
      (traceStrings E (packTrace k C.q F.length T R Z) (mark F)) (nextStateFormula k) ↔
    c'.state=(C.rows.getD r (defaultRow C.q)).dest := by
  rw [literal_next_state_bits]
  have hbit : ∀ s≤C.q+1, bitAt (packTrace k C.q F.length T R Z)
      (rowBaseN k C.q (width C.q) F.length T (i+1)+s) ↔ s=c'.state := by
    intro s hs
    unfold bitAt
    rw [rowBaseN_exact,packed_state_bit hg (show i+1≤T by omega) hs,henc]
    change (oneHot (C.q+2) c'.state).getD s false=true ↔ _
    rw [oneHot_get (by omega)];simp
  constructor
  · rintro ⟨s,hs,hb,hd⟩
    have he := (hbit s hs).mp hb
    subst s
    exact (parsed_dest_bits hp hr hR hpre hs).mp hd
  · intro h
    exact ⟨c'.state,hi.1,(hbit _ hi.1).mpr rfl,(parsed_dest_bits hp hr hR hpre hi.1).mpr h⟩

def nextOutputFormula (k : Kind) := dynNextOutput k (free 4) (free 5) 0

def OutputN (q b n T i r : Nat) (E W : Bits) : Prop :=
  ∃ old≤T,bitAt W (outLenAtN .search q b n T i old) ∧
    ∃ new≤T,bitAt W (outLenAtN .search q b n T (i+1) new) ∧
      ∃ act≤2,PairAt E (actionN .search q b r 5) act ∧
        ((act=0 ∧ new=old) ∨ (act≠0 ∧ new=old+1 ∧
          (bitAt W (outBitAtN .search q b n T (i+1) old) ↔ act=2))) ∧
        ∀ j≤T,j<old→(bitAt W (outBitAtN .search q b n T i j) ↔
          bitAt W (outBitAtN .search q b n T (i+1) j))

theorem literal_output_bits (q b n T i r : Nat) (E W F : Bits) :
    Eval listModel (stepEnv q b n T i r 0) (traceStrings E W F) (nextOutputFormula .search) ↔
    OutputN q b n T i r E W := by
  simp [nextOutputFormula,dynNextOutput,existsN,all,iff,imp,lt,twoBitValue,sameBit,Eval,evalTerm,listModel,
    stepEnv,traceStrings,free,eq,le,bit,NativeFormula.and,NativeFormula.or,NativeFormula.not,add,mul,zero,one,succ,
    numeral,eval_natTerm_expanded,push,dynAction,dynCodeRow,dynOutLen,dynOutBit,dynBase,dynRowSize,dynOutBase,
    dynCellBase,dynHeadBase,dynT,dynB,dynN,dynQ,dynK,dynRankSize,bitAt,actionN,codeRowN,outLenAtN,outBitAtN,
    rowBaseN,PairAt,OutputN,tapes,fields,Nat.add_assoc,Nat.lt_iff_le_and_ne,and_imp]
  constructor <;> rintro ⟨old,ho,hob,new,hn,hnb,act,ha,hp,hchange,hprefix⟩ <;>
    refine ⟨old,ho,hob,new,hn,hnb,act,ha,hp,?_,?_⟩
  · rcases hchange with h|⟨hna,he,h1,h2⟩
    · exact Or.inl h
    · exact Or.inr ⟨hna,he,⟨h1,h2⟩⟩
  · intro j hj hj' hne
    exact Bool.eq_iff_iff.mpr ⟨(hprefix j hj hj' hne).1,(hprefix j hj hj' hne).2⟩
  · rcases hchange with h|⟨hna,he,hiff⟩
    · exact Or.inl h
    · exact Or.inr ⟨hna,he,hiff.mp,hiff.mpr⟩
  · intro j hj hj' hne
    have hh := Bool.eq_iff_iff.mp (hprefix j hj hj' hne)
    exact ⟨hh.mp,hh.mpr⟩

theorem literal_decision_output (q b n T i r : Nat) (E W F : Bits) :
    Eval listModel (stepEnv q b n T i r 0) (traceStrings E W F) (nextOutputFormula .decision) := by
  simp [nextOutputFormula,dynNextOutput,Eval]

/-- Actual append action is no bit, false, or true, and the complete
new output (not just a designated bit) is fixed by the literal clause. -/
theorem literal_output_actual {C : Code} {E F : Bits} {T i r : Nat}
    {R : List Bits} {Z : List WireRow} {c c' : Config}
    (hp : parseMarked .search E=some C) (hr : r<C.rows.length)
    (hg : (packedCodec .search C.q F.length T).good (R,Z)) (ht : i<T)
    (hc : Z.getD i dummyWire=encodeWire .search C.q F.length T c)
    (hc' : Z.getD (i+1) dummyWire=encodeWire .search C.q F.length T c')
    (hi : Inv .search (some C) F T i c) (hi' : Inv .search (some C) F T (i+1) c') :
    Eval listModel (stepEnv C.q (width C.q) F.length T i r 0)
      (traceStrings E (packTrace .search C.q F.length T R Z) (mark F)) (nextOutputFormula .search) ↔
    c'.output=c.output++appendAction .search ((C.rows.getD r (defaultRow C.q)).actions.getD 5 0) := by
  let W:=packTrace .search C.q F.length T R Z
  let a:=(C.rows.getD r (defaultRow C.q)).actions.getD 5 0
  have ha : a<3 := by
    have hlegal := (parseMarked_rows hp).2 _ (getD_mem (d:=defaultRow C.q) hr)
    exact hlegal.2.2 _ (getD_mem (by rw [hlegal.2.1];decide))
  have hp' : ∀ v,PairAt E (actionN .search C.q (width C.q) r 5) v ↔ v=a :=
    fun _=>parsed_action_pair hp hr (by decide)
  have hlen : ∀ t≤T, ∀ (d : Config),Z.getD t dummyWire=encodeWire .search C.q F.length T d →
      ∀ l≤T,bitAt W (outLenAtN .search C.q (width C.q) F.length T t l) ↔ l=d.output.length := by
    intro t ht' d hd l hl
    unfold bitAt outLenAtN
    rw [rowBaseN_exact]
    have he : C.q+2+(F.length+2)+tapes .search*(T+1)+(2*tapes .search)*(T+1)+l=
        outBase .search C.q F.length T+l := by
      simp [outBase,cellBase,headBase,stateWidth,inWidth,headWidth,cellWidth,tapes,Nat.add_assoc,← Nat.mul_assoc,Nat.mul_comm (T+1) 2]
    rw [he,packed_outLen_bit hg ht' hl,hd]
    change (oneHot (T+1) d.output.length).getD l false=true ↔ _
    rw [oneHot_get (by omega)];simp
  have hbit : ∀ t≤T, ∀ (d : Config),Z.getD t dummyWire=encodeWire .search C.q F.length T d →
      ∀ j≤T,j<d.output.length→
      W.getD (outBitAtN .search C.q (width C.q) F.length T t j) false=d.output.getD j false := by
    intro t ht' d hd j hj hj'
    unfold outBitAtN outLenAtN
    rw [rowBaseN_exact]
    have he : C.q+2+(F.length+2)+tapes .search*(T+1)+(2*tapes .search)*(T+1)+(T+1+j)=
        outBase .search C.q F.length T+(T+1)+j := by
      simp [outBase,cellBase,headBase,stateWidth,inWidth,headWidth,cellWidth,tapes,Nat.add_assoc,← Nat.mul_assoc,Nat.mul_comm (T+1) 2]
    rw [he,packed_outBit_bit hg ht' hj,hd]
    change (d.output++List.replicate (T+1-d.output.length) false).getD j false=d.output.getD j false
    exact append_getD_left _ _ _ hj'
  have ho : c.output.length≤i := hi.2.2.2.2.2.2
  have hn : c'.output.length≤i+1 := hi'.2.2.2.2.2.2
  rw [literal_output_bits]
  change OutputN C.q (width C.q) F.length T i r E W ↔ c'.output=c.output++appendAction .search a
  unfold OutputN
  constructor
  · rintro ⟨old,hold,hob,new,hnew,hnb,act,hact,hpair,hchange,hprefix⟩
    have heo := (hlen i (by omega) c hc old hold).mp hob
    have hen := (hlen (i+1) (by omega) c' hc' new hnew).mp hnb
    have hea := (hp' act).mp hpair
    subst old; subst new; subst act
    have hpres : ∀ j<c.output.length,j<c'.output.length→c'.output.getD j false=c.output.getD j false := by
      intro j hj hj'
      have h := hprefix j (by omega) hj
      unfold bitAt at h
      rw [hbit i (by omega) c hc j (by omega) hj,
        hbit (i+1) (by omega) c' hc' j (by omega) hj'] at h
      exact (Bool.eq_iff_iff.mpr h).symm
    rcases hchange with ⟨hz,hlen⟩ | ⟨hne,hlen,hnewbit⟩
    · simp only [appendAction,if_pos rfl,if_true,hz,List.append_nil]
      exact bits_eq_of_getD hlen (fun j hj=>hpres j (by omega) hj)
    · simp only [appendAction,if_pos rfl,if_true,if_neg hne]
      apply bits_eq_of_getD (by simp [hlen])
      intro j hj
      by_cases hj' : j<c.output.length
      · rw [append_getD_left _ _ _ hj']
        exact hpres j hj' hj
      · have he : j=c.output.length := by omega
        subst j
        have hh := hbit (i+1) (by omega) c' hc' c.output.length (by omega) (by omega)
        unfold bitAt at hnewbit
        rw [hh] at hnewbit
        have hlast := append_getD_right c.output [decide (a=2)] false 0
        simp only [Nat.add_zero,List.getD_cons_zero] at hlast
        rw [hlast]
        cases hb : c'.output.getD c.output.length false <;> simp_all
  · intro he
    have hpfx : ∀ j≤T,j<c.output.length→
        (bitAt W (outBitAtN .search C.q (width C.q) F.length T i j) ↔
          bitAt W (outBitAtN .search C.q (width C.q) F.length T (i+1) j)) := by
      intro j hj hj'
      have hj'' : j<c'.output.length := by rw [he,List.length_append];omega
      unfold bitAt
      rw [hbit i (by omega) c hc j hj hj',hbit (i+1) (by omega) c' hc' j hj hj'',he,
        append_getD_left _ _ _ hj']
    refine ⟨c.output.length,by omega,(hlen i (by omega) c hc _ (by omega)).mpr rfl,
      c'.output.length,by omega,(hlen (i+1) (by omega) c' hc' _ (by omega)).mpr rfl,
      a,by omega,(hp' a).mpr rfl,?_,hpfx⟩
    by_cases hz : a=0
    · left; exact ⟨hz,by simp only [he,appendAction,if_pos rfl,if_true,if_pos hz,List.append_nil]⟩
    · right
      have hlen' : c'.output.length=c.output.length+1 := by simp only [he,appendAction,if_pos rfl,if_true,if_neg hz,List.append_nil,List.length_append,List.length_cons,List.length_nil,Nat.add_zero]
      refine ⟨hz,hlen',?_⟩
      unfold bitAt
      rw [hbit (i+1) (by omega) c' hc' c.output.length (by omega) (by omega),he]
      simp only [appendAction,if_pos rfl,if_true,if_neg hz]
      have hlast := append_getD_right c.output [decide (a=2)] false 0
      simp only [Nat.add_zero,List.getD_cons_zero] at hlast
      rw [hlast]
      simp

def digitEnv (q b n T i : Nat) (work : List Nat) : NEnv listModel := fun j=>
  if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then i else work.getD (j-5) 0

def readWorkFormula (k : Kind) := dynReadWork k (free 4) ((List.range (tapes k)).map (fun j=>free (5+j))) 0

def ReadAtN (k : Kind) (q b n T i : Nat) (W : Bits) (j a : Nat) : Prop :=
  ∃ h≤T,bitAt W (headAtN k q b n T i j h) ∧ PairAt W (cellAtN k q b n T i j h) a

theorem literal_read_work_bits (k : Kind) (q b n T i : Nat) (E W F : Bits) (work : List Nat) :
    Eval listModel (digitEnv q b n T i work) (traceStrings E W F) (readWorkFormula k) ↔
      ∀ j<tapes k,ReadAtN k q b n T i W j (work.getD j 0) := by
  cases k <;> simp [readWorkFormula,dynReadWork,fixedConj,List.range,List.range.loop,existsN,twoBitValue,
    Eval,evalTerm,listModel,digitEnv,traceStrings,free,eq,le,bit,NativeFormula.and,NativeFormula.or,NativeFormula.not,
    add,mul,zero,one,succ,numeral,eval_natTerm_expanded,push,dynHead,dynCell,dynBase,dynRowSize,dynOutBase,
    dynCellBase,dynHeadBase,dynT,dynB,dynN,dynQ,dynK,dynRankSize,bitAt,ReadAtN,PairAt,headAtN,cellAtN,
    rowBaseN,tapes,Nat.add_assoc]
  all_goals constructor
  case search.mp =>
    intro h j hj
    have hjs : j=0∨j=1 := by omega
    rcases hjs with rfl|rfl
    · simpa [Nat.add_assoc] using h.1
    · simpa [Nat.add_assoc] using h.2
  case search.mpr =>
    intro h
    exact ⟨by simpa [Nat.add_assoc] using h 0 (by decide),by simpa [Nat.add_assoc] using h 1 (by decide)⟩
  case decision.mp =>
    intro h j hj
    have hjs : j=0∨j=1∨j=2∨j=3∨j=4 := by omega
    rcases hjs with rfl|rfl|rfl|rfl|rfl
    · simpa [Nat.add_assoc] using h.1
    · simpa [Nat.add_assoc] using h.2.1
    · simpa [Nat.add_assoc] using h.2.2.1
    · simpa [Nat.add_assoc] using h.2.2.2.1
    · simpa [Nat.add_assoc] using h.2.2.2.2
  case decision.mpr =>
    intro h
    exact ⟨by simpa [Nat.add_assoc] using h 0 (by decide),by simpa [Nat.add_assoc] using h 1 (by decide),by simpa [Nat.add_assoc] using h 2 (by decide),
      by simpa [Nat.add_assoc] using h 3 (by decide),by simpa [Nat.add_assoc] using h 4 (by decide)⟩

theorem literal_read_work_actual {k : Kind} {C : Code} {E F : Bits} {T i : Nat}
    {R : List Bits} {Z : List WireRow} {c : Config} {work : List Nat}
    (hg : (packedCodec k C.q F.length T).good (R,Z)) (ht : i≤T)
    (hc : Z.getD i dummyWire=encodeWire k C.q F.length T c)
    (hi : Inv k (some C) F T i c) (hwlen : work.length=tapes k) :
    Eval listModel (digitEnv C.q (width C.q) F.length T i work)
      (traceStrings E (packTrace k C.q F.length T R Z) (mark F)) (readWorkFormula k) ↔
      work=scannedWork k c := by
  rw [literal_read_work_bits]
  let W:=packTrace k C.q F.length T R Z
  have hlocal : ∀ j<tapes k,ReadAtN k C.q (width C.q) F.length T i W j (work.getD j 0) ↔
      work.getD j 0=(c.workCells.getD j []).getD (c.workHeads.getD j 0) 0 := by
    intro j hj
    obtain ⟨_,_,hlen,hb,hclen,hcv,_⟩:=hi
    have hhead : c.workHeads.getD j 0≤T := Nat.le_trans (hb _ (getD_mem (by omega))) ht
    have hval := hcv (c.workCells.getD j []) (getD_mem (by omega))
    have hhot : ∀ h≤T,bitAt W (headAtN k C.q (width C.q) F.length T i j h) ↔ h=c.workHeads.getD j 0 := by
      intro h hh
      unfold headAtN bitAt
      rw [rowBaseN_exact]
      have he : C.q+2+(F.length+2)+j*(T+1)+h = headBase C.q F.length+j*(T+1)+h := rfl
      rw [he,packed_head_bit hg ht hj hh,hc]
      change ((c.workHeads.map (oneHot (T+1))).getD j []).getD h false=true ↔ _
      rw [getD_map_in _ _ 0 [] (by omega),oneHot_get (by omega)];simp
    have hpair : ∀ h≤T,PairAt W (cellAtN k C.q (width C.q) F.length T i j h) (work.getD j 0) ↔
        work.getD j 0=(c.workCells.getD j []).getD h 0 := by
      intro h hh
      have ha : (c.workCells.getD j []).getD h 0<3 := hval.2 _ (getD_mem (by have := hval.1;omega))
      have h0 : ∀ a<2,W.getD (cellAtN k C.q (width C.q) F.length T i j h+a) false=
          (beBits 2 ((c.workCells.getD j []).getD h 0)).getD a false := by
        intro a ha
        unfold cellAtN
        rw [rowBaseN_exact]
        have he : C.q+2+(F.length+2)+tapes k*(T+1)+2*(j*(T+1)+h)=cellBase k C.q F.length T+2*(j*(T+1)+h) := rfl
        rw [he,Nat.add_assoc (rowBase k C.q F.length T i) _ a,packed_cell_bit hg ht hj hh ha,hc]
        change (((c.workCells.map (fun xs=>xs.map (beBits 2))).getD j []).getD h []).getD a false=_
        rw [getD_map_in _ _ [] [] (by omega),getD_map_in _ _ 0 [] (by have := hval.1;omega)]
      rw [pairAt_transport (by simpa using h0 0 (by decide)) (h0 1 (by decide)),
        pairAt_decode (beBits_length _ _),decodeTrit_encode _ ha]
      simp [eq_comm]
    constructor
    · rintro ⟨h,hh,hb,hp⟩
      have he := (hhot h hh).mp hb
      subst h
      exact (hpair _ hh).mp hp
    · intro he
      exact ⟨_,hhead,(hhot _ hhead).mpr rfl,(hpair _ hhead).mpr he⟩
  have hscan : ∀ j<tapes k,(scannedWork k c).getD j 0=
      (c.workCells.getD j []).getD (c.workHeads.getD j 0) 0 := by
    intro j hj
    simp [scannedWork,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj]
  have hslen : (scannedWork k c).length=tapes k := by simp [scannedWork]
  constructor
  · intro h
    apply List.ext_getElem (hwlen.trans hslen.symm)
    intro j hj hj'
    have he := (hlocal j (by omega)).mp (h j (by omega))
    rw [← hscan j (by omega)] at he
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hj'] using he
  · intro he j hj
    apply (hlocal j hj).mpr
    rw [he,hscan j hj]


#print axioms literal_input_symbol
#print axioms literal_freeze_bits
#print axioms literal_freeze_wire
#print axioms literal_initial_bits
#print axioms packed_initial_wire
#print axioms literal_step_split
#print axioms freezeN_equals_formula
#print axioms literal_terminal_step_wire
#print axioms literal_terminal_step_config
#print axioms decodeTrit_canonical
#print axioms decodeList_canonical
#print axioms decodeHot_canonical
#print axioms decodeWire_canonical
#print axioms getD_map_in
#print axioms hotAt_oneHot
#print axioms pairAt_beBits_zero
#print axioms encoded_shape_inv
#print axioms wire_shape_canonical
#print axioms wire_shape_terminal_actual
#print axioms initial_wire_config
#print axioms literal_initial_actual
#print axioms literal_next_input_bits
#print axioms literal_next_state_bits
#print axioms parsed_action_pair
#print axioms literal_next_input_actual
#print axioms parsed_dest_bits
#print axioms literal_next_state_actual
#print axioms literal_output_bits
#print axioms literal_decision_output
#print axioms literal_output_actual
#print axioms literal_read_work_bits
#print axioms literal_read_work_actual

end PaperI.TransitionProof
