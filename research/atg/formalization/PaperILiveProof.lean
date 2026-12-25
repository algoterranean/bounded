import PaperITransitionProof

set_option linter.unusedSimpArgs false
namespace PaperI.LiveProof
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.DynamicProof PaperI.TransitionProof

def nextWorkFormula (k : Kind) := dynNextWork k (free 4) (free 5) 0

def WorkUpdateN (k : Kind) (q b n T i j old wr : Nat) (W : Bits) : Prop :=
  ∀ x≤T,(x=old→PairAt W (cellAtN k q b n T (i+1) j x) wr) ∧
    (x≠old→(bitAt W (cellAtN k q b n T i j x) ↔ bitAt W (cellAtN k q b n T (i+1) j x)) ∧
      (bitAt W (cellAtN k q b n T i j x+1) ↔ bitAt W (cellAtN k q b n T (i+1) j x+1)))

def WorkN (k : Kind) (q b n T i r : Nat) (E W : Bits) : Prop :=
  ∀ j<tapes k,∃ old≤T,bitAt W (headAtN k q b n T i j old) ∧
    ∃ new≤T,bitAt W (headAtN k q b n T (i+1) j new) ∧
      ∃ wr≤2,PairAt E (actionN k q b r j) wr ∧
        ∃ mv≤2,PairAt E (actionN k q b r (tapes k+1+j)) mv ∧
          new=moveHead old mv ∧ WorkUpdateN k q b n T i j old wr W

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
theorem literal_next_work_bits (k : Kind) (q b n T i r : Nat) (E W F : Bits) :
    Eval listModel (stepEnv q b n T i r 0) (traceStrings E W F) (nextWorkFormula k) ↔
    WorkN k q b n T i r E W := by
  have hnorm : Eval listModel (stepEnv q b n T i r 0) (traceStrings E W F) (nextWorkFormula k) ↔
    ∀ j<tapes k, ∃ old≤T,bitAt W (headAtN k q b n T i j old) ∧
      ∃ new≤T,bitAt W (headAtN k q b n T (i+1) j new) ∧
        ∃ wr≤2,PairAt E (actionN k q b r j) wr ∧
          ∃ mv≤2,PairAt E (actionN k q b r (tapes k+1+j)) mv ∧
            Eval listModel (moveEnv old new mv 0) (fun _=>[]) moveFormula ∧
            WorkUpdateN k q b n T i j old wr W := by
    cases k <;>
      simp [nextWorkFormula,dynNextWork,existsN,all,iff,imp,lt,twoBitValue,sameBit,moveFormula,moveRelation,leftMove,
        Eval,evalTerm,listModel,stepEnv,traceStrings,free,eq,le,bit,NativeFormula.and,NativeFormula.or,NativeFormula.not,
        add,mul,zero,one,succ,numeral,eval_natTerm_expanded,push,dynAction,dynCodeRow,dynHead,dynCell,dynBase,
        dynRowSize,dynOutBase,dynCellBase,dynHeadBase,dynT,dynB,dynN,dynQ,dynK,dynRankSize,bitAt,
        actionN,codeRowN,headAtN,cellAtN,rowBaseN,PairAt,WorkUpdateN,moveEnv,tapes,fields,
        Nat.add_assoc,Nat.lt_iff_le_and_ne,and_imp]
    all_goals simp only [← iff_iff_implies_and_implies]
    all_goals simp
  rw [hnorm]
  constructor
  · intro h j hj
    obtain ⟨old,ho,hob,new,hn,hnb,wr,hw,hwp,mv,hm,hmp,hmv,hupdate⟩:=h j hj
    exact ⟨old,ho,hob,new,hn,hnb,wr,hw,hwp,mv,hm,hmp,(moveFormula_exact old new mv (by omega)).mp hmv,hupdate⟩
  · intro h j hj
    obtain ⟨old,ho,hob,new,hn,hnb,wr,hw,hwp,mv,hm,hmp,hmv,hupdate⟩:=h j hj
    exact ⟨old,ho,hob,new,hn,hnb,wr,hw,hwp,mv,hm,hmp,(moveFormula_exact old new mv (by omega)).mpr hmv,hupdate⟩

theorem nat_list_eq_of_getD {α : Type} {xs ys : List α} (d : α)
    (h : xs.length=ys.length) (hh : ∀ j<xs.length,xs.getD j d=ys.getD j d) : xs=ys := by
  apply List.ext_getElem h
  intro j hj hj'
  simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj,List.getElem?_eq_getElem hj'] using hh j hj

theorem getD_set_in {α : Type} (xs : List α) (d a : α) {i j : Nat} (hi : i<xs.length) :
    (xs.set i a).getD j d=if j=i then a else xs.getD j d := by
  by_cases h : j=i
  · subst j;simp [List.getD_eq_getElem?_getD,List.getElem?_set,hi]
  · simp [List.getD_eq_getElem?_getD,List.getElem?_set,h,Ne.symm h]

theorem packed_encoded_head {k : Kind} {q n T t : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) (ht : t≤T) {c : Config}
    (hc : Z.getD t dummyWire=encodeWire k q n T c) (hhlen : c.workHeads.length=tapes k)
    {j h : Nat} (hj : j<tapes k) (hh : h≤T) :
    bitAt (packTrace k q n T R Z) (headAtN k q (width q) n T t j h) ↔ h=c.workHeads.getD j 0 := by
  unfold headAtN bitAt
  rw [rowBaseN_exact]
  have he : q+2+(n+2)+j*(T+1)+h=headBase q n+j*(T+1)+h := rfl
  rw [he,packed_head_bit hg ht hj hh,hc]
  change ((c.workHeads.map (oneHot (T+1))).getD j []).getD h false=true ↔ _
  rw [getD_map_in _ _ 0 [] (by omega),oneHot_get (by omega)];simp

theorem packed_encoded_cell {k : Kind} {q n T t : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) (ht : t≤T) {c : Config}
    (hc : Z.getD t dummyWire=encodeWire k q n T c) (hclen : c.workCells.length=tapes k)
    {j x a : Nat} (hj : j<tapes k) (hx : x≤T) (ha : a<2)
    (hcell : (c.workCells.getD j []).length=T+1) :
    (packTrace k q n T R Z).getD (cellAtN k q (width q) n T t j x+a) false=
    (beBits 2 ((c.workCells.getD j []).getD x 0)).getD a false := by
  unfold cellAtN
  rw [rowBaseN_exact]
  have he : q+2+(n+2)+tapes k*(T+1)+2*(j*(T+1)+x)=cellBase k q n T+2*(j*(T+1)+x) := rfl
  rw [he,Nat.add_assoc (rowBase k q n T t) _ a,packed_cell_bit hg ht hj hx ha,hc]
  change (((c.workCells.map (fun xs=>xs.map (beBits 2))).getD j []).getD x []).getD a false=_
  rw [getD_map_in _ _ [] [] (by omega),getD_map_in _ _ 0 [] (by omega)]

theorem packed_encoded_pair {k : Kind} {q n T t : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) (ht : t≤T) {c : Config}
    (hc : Z.getD t dummyWire=encodeWire k q n T c) (hclen : c.workCells.length=tapes k)
    {j x wr : Nat} (hj : j<tapes k) (hx : x≤T)
    (hcell : (c.workCells.getD j []).length=T+1) (hval : (c.workCells.getD j []).getD x 0<3) :
    PairAt (packTrace k q n T R Z) (cellAtN k q (width q) n T t j x) wr ↔
    wr=(c.workCells.getD j []).getD x 0 := by
  rw [pairAt_transport (by simpa using packed_encoded_cell hg ht hc hclen hj hx (show 0<2 by decide) hcell)
    (packed_encoded_cell hg ht hc hclen hj hx (show 1<2 by decide) hcell),pairAt_decode (beBits_length _ _),
    decodeTrit_encode _ hval]
  simp [eq_comm]

theorem packed_cell_unchanged {k : Kind} {q n T i : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) (ht : i<T) {c c' : Config}
    (hc : Z.getD i dummyWire=encodeWire k q n T c) (hc' : Z.getD (i+1) dummyWire=encodeWire k q n T c')
    (hclen : c.workCells.length=tapes k) (hclen' : c'.workCells.length=tapes k)
    {j x : Nat} (hj : j<tapes k) (hx : x≤T)
    (hcell : (c.workCells.getD j []).length=T+1) (hcell' : (c'.workCells.getD j []).length=T+1)
    (hv : (c.workCells.getD j []).getD x 0<3) (hv' : (c'.workCells.getD j []).getD x 0<3) :
    ((bitAt (packTrace k q n T R Z) (cellAtN k q (width q) n T i j x) ↔
      bitAt (packTrace k q n T R Z) (cellAtN k q (width q) n T (i+1) j x)) ∧
    (bitAt (packTrace k q n T R Z) (cellAtN k q (width q) n T i j x+1) ↔
      bitAt (packTrace k q n T R Z) (cellAtN k q (width q) n T (i+1) j x+1))) ↔
    (c'.workCells.getD j []).getD x 0=(c.workCells.getD j []).getD x 0 := by
  let a := (c.workCells.getD j []).getD x 0
  let a' := (c'.workCells.getD j []).getD x 0
  have h0 := packed_encoded_cell hg (show i≤T by omega) hc hclen hj hx (show 0<2 by decide) hcell
  have h0' := packed_encoded_cell hg (show i+1≤T by omega) hc' hclen' hj hx (show 0<2 by decide) hcell'
  have h1 := packed_encoded_cell hg (show i≤T by omega) hc hclen hj hx (show 1<2 by decide) hcell
  have h1' := packed_encoded_cell hg (show i+1≤T by omega) hc' hclen' hj hx (show 1<2 by decide) hcell'
  simp only [Nat.add_zero] at h0 h0'
  unfold bitAt
  rw [h0,h0',h1,h1']
  change (((beBits 2 a).getD 0 false=true ↔ (beBits 2 a').getD 0 false=true) ∧
    ((beBits 2 a).getD 1 false=true ↔ (beBits 2 a').getD 1 false=true)) ↔ a'=a
  constructor
  · rintro ⟨h0,h1⟩
    have he : beBits 2 a=beBits 2 a' := by
      apply bits_eq_of_getD (by simp [beBits_length])
      intro y hy
      rw [beBits_length] at hy
      have hys : y=0∨y=1 := by omega
      rcases hys with rfl|rfl
      · exact Bool.eq_iff_iff.mpr h0
      · exact Bool.eq_iff_iff.mpr h1
    have hdecode := decodeTrit_encode a hv
    rw [he,decodeTrit_encode a' hv'] at hdecode
    exact Option.some.inj hdecode
  · intro he
    rw [he]
    exact ⟨Iff.rfl,Iff.rfl⟩

/-- The live work-tape clause fixes all heads and all tape cells, with
writes at the old scanning position only. -/
theorem literal_next_work_actual {k : Kind} {C : Code} {E F : Bits} {T i r : Nat}
    {R : List Bits} {Z : List WireRow} {c c' : Config}
    (hp : parseMarked k E=some C) (hr : r<C.rows.length)
    (hg : (packedCodec k C.q F.length T).good (R,Z)) (ht : i<T)
    (hc : Z.getD i dummyWire=encodeWire k C.q F.length T c)
    (hc' : Z.getD (i+1) dummyWire=encodeWire k C.q F.length T c')
    (hi : Inv k (some C) F T i c) (hi' : Inv k (some C) F T (i+1) c') :
    Eval listModel (stepEnv C.q (width C.q) F.length T i r 0)
      (traceStrings E (packTrace k C.q F.length T R Z) (mark F)) (nextWorkFormula k) ↔
    c'.workHeads=(applyRow k F c (C.rows.getD r (defaultRow C.q))).workHeads ∧
    c'.workCells=(applyRow k F c (C.rows.getD r (defaultRow C.q))).workCells := by
  rw [literal_next_work_bits]
  let W:=packTrace k C.q F.length T R Z
  let row:=C.rows.getD r (defaultRow C.q)
  obtain ⟨_,_,hhl,hhead,hcl,hcells,_⟩:=hi
  obtain ⟨_,_,hhl',hhead',hcl',hcells',_⟩:=hi'
  have hrule := (parseMarked_rows hp).2 row (getD_mem (d:=defaultRow C.q) hr)
  have hjfields : ∀ j<tapes k,j<fields k ∧ tapes k+1+j<fields k := by
    cases k <;> simp [tapes,fields] <;> omega
  have hrow : ∀ j<tapes k,
      row.actions.getD j 0<3 ∧ row.actions.getD (tapes k+1+j) 0<3 := by
    intro j hj
    refine ⟨hrule.2.2 _ (getD_mem (by rw [hrule.2.1];exact (hjfields j hj).1)),
      hrule.2.2 _ (getD_mem (by rw [hrule.2.1];exact (hjfields j hj).2))⟩
  have hhead0 : ∀ j<tapes k,c.workHeads.getD j 0≤T := by
    intro j hj; exact Nat.le_trans (hhead _ (getD_mem (by omega))) (by omega)
  have hhead1 : ∀ j<tapes k,c'.workHeads.getD j 0≤T := by
    intro j hj; exact Nat.le_trans (hhead' _ (getD_mem (by omega))) (by omega)
  have hshape0 : ∀ j<tapes k,(c.workCells.getD j []).length=T+1 ∧
      ∀ x≤T,(c.workCells.getD j []).getD x 0<3 := by
    intro j hj
    have h := hcells _ (getD_mem (d:=[]) (by omega : j<c.workCells.length))
    exact ⟨h.1,fun x hx=>h.2 _ (getD_mem (by have := h.1;omega))⟩
  have hshape1 : ∀ j<tapes k,(c'.workCells.getD j []).length=T+1 ∧
      ∀ x≤T,(c'.workCells.getD j []).getD x 0<3 := by
    intro j hj
    have h := hcells' _ (getD_mem (d:=[]) (by omega : j<c'.workCells.length))
    exact ⟨h.1,fun x hx=>h.2 _ (getD_mem (by have := h.1;omega))⟩
  have hlocal : ∀ j<tapes k,
      (∃ old≤T,bitAt W (headAtN k C.q (width C.q) F.length T i j old) ∧
       ∃ new≤T,bitAt W (headAtN k C.q (width C.q) F.length T (i+1) j new) ∧
       ∃ wr≤2,PairAt E (actionN k C.q (width C.q) r j) wr ∧
       ∃ mv≤2,PairAt E (actionN k C.q (width C.q) r (tapes k+1+j)) mv ∧
          new=moveHead old mv ∧ WorkUpdateN k C.q (width C.q) F.length T i j old wr W) ↔
      (c'.workHeads.getD j 0=moveHead (c.workHeads.getD j 0) (row.actions.getD (tapes k+1+j) 0) ∧
       c'.workCells.getD j []=(c.workCells.getD j []).set (c.workHeads.getD j 0) (row.actions.getD j 0)) := by
    intro j hj
    have hh0 : ∀ h≤T,bitAt W (headAtN k C.q (width C.q) F.length T i j h) ↔ h=c.workHeads.getD j 0 :=
      fun h hh=>packed_encoded_head hg (by omega) hc hhl hj hh
    have hh1 : ∀ h≤T,bitAt W (headAtN k C.q (width C.q) F.length T (i+1) j h) ↔ h=c'.workHeads.getD j 0 :=
      fun h hh=>packed_encoded_head hg (by omega) hc' hhl' hj hh
    have hwp : ∀ wr,PairAt E (actionN k C.q (width C.q) r j) wr ↔ wr=row.actions.getD j 0 :=
      fun _=>parsed_action_pair hp hr (hjfields j hj).1
    have hmp : ∀ mv,PairAt E (actionN k C.q (width C.q) r (tapes k+1+j)) mv ↔ mv=row.actions.getD (tapes k+1+j) 0 :=
      fun _=>parsed_action_pair hp hr (hjfields j hj).2
    have hup : WorkUpdateN k C.q (width C.q) F.length T i j (c.workHeads.getD j 0) (row.actions.getD j 0) W ↔
        c'.workCells.getD j []=(c.workCells.getD j []).set (c.workHeads.getD j 0) (row.actions.getD j 0) := by
      let old:=c.workHeads.getD j 0
      let wr:=row.actions.getD j 0
      let xs:=c.workCells.getD j []
      let ys:=c'.workCells.getD j []
      have hxlen : xs.length=T+1 := (hshape0 j hj).1
      have hylen : ys.length=T+1 := (hshape1 j hj).1
      have hold : old<xs.length := by have := hhead0 j hj;omega
      have hp0 : ∀ x≤T,PairAt W (cellAtN k C.q (width C.q) F.length T (i+1) j x) wr ↔
          wr=ys.getD x 0 := fun x hx => packed_encoded_pair hg (by omega) hc' hcl' hj hx hylen ((hshape1 j hj).2 x hx)
      have hunch : ∀ x≤T,
          ((bitAt W (cellAtN k C.q (width C.q) F.length T i j x) ↔
            bitAt W (cellAtN k C.q (width C.q) F.length T (i+1) j x)) ∧
          (bitAt W (cellAtN k C.q (width C.q) F.length T i j x+1) ↔
            bitAt W (cellAtN k C.q (width C.q) F.length T (i+1) j x+1))) ↔
          ys.getD x 0=xs.getD x 0 := fun x hx=>packed_cell_unchanged hg ht hc hc' hcl hcl' hj hx hxlen hylen
            ((hshape0 j hj).2 x hx) ((hshape1 j hj).2 x hx)
      change WorkUpdateN k C.q (width C.q) F.length T i j old wr W ↔ ys=xs.set old wr
      unfold WorkUpdateN
      constructor
      · intro h
        apply nat_list_eq_of_getD 0 (by rw [List.length_set,hxlen,hylen])
        intro x hx
        have hxt : x≤T := by omega
        rw [getD_set_in _ _ _ hold]
        by_cases he : x=old
        · rw [if_pos he]
          exact ((hp0 x hxt).mp ((h x hxt).1 he)).symm
        · rw [if_neg he]
          exact (hunch x hxt).mp ((h x hxt).2 he)
      · intro he x hx
        have hbit : ys.getD x 0=if x=old then wr else xs.getD x 0 := by rw [he,getD_set_in _ _ _ hold]
        constructor
        · intro h; apply (hp0 x hx).mpr;rw [hbit,if_pos h]
        · intro h; apply (hunch x hx).mpr;rw [hbit,if_neg h]
    constructor
    · rintro ⟨old,ho,hob,new,hn,hnb,wr,hwr,hwp',mv,hmv,hmp',hrel,hupdate⟩
      have ho' := (hh0 old ho).mp hob
      have hn' := (hh1 new hn).mp hnb
      have hw' := (hwp wr).mp hwp'
      have hm' := (hmp mv).mp hmp'
      subst old;subst new;subst wr;subst mv
      exact ⟨hrel,hup.mp hupdate⟩
    · rintro ⟨hhead,hcell⟩
      exact ⟨_,hhead0 j hj,(hh0 _ (hhead0 j hj)).mpr rfl,
        _,hhead1 j hj,(hh1 _ (hhead1 j hj)).mpr rfl,
        _,by have := (hrow j hj).1;omega,(hwp _).mpr rfl,
        _,by have := (hrow j hj).2;omega,(hmp _).mpr rfl,hhead,hup.mpr hcell⟩
  have hheadmap : ∀ j<tapes k,(applyRow k F c row).workHeads.getD j 0=
      moveHead (c.workHeads.getD j 0) (row.actions.getD (tapes k+1+j) 1) := by
    intro j hj;simp [applyRow,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj]
  have hcellmap : ∀ j<tapes k,(applyRow k F c row).workCells.getD j []=
      (c.workCells.getD j []).set (c.workHeads.getD j 0) (row.actions.getD j 0) := by
    intro j hj;simp [applyRow,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj]
  have hmvdefault : ∀ j<tapes k,row.actions.getD (tapes k+1+j) 1=row.actions.getD (tapes k+1+j) 0 := by
    intro j hj
    have hh : tapes k+1+j<row.actions.length := by rw [hrule.2.1];exact (hjfields j hj).2
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
  unfold WorkN
  constructor
  · intro h
    constructor
    · apply nat_list_eq_of_getD 0 (by simp [hhl',applyRow])
      intro j hj
      have hj' : j<tapes k := by omega
      rw [hheadmap j hj',hmvdefault j hj']
      exact ((hlocal j hj').mp (h j hj')).1
    · apply nat_list_eq_of_getD [] (by simp [hcl',applyRow])
      intro j hj
      have hj' : j<tapes k := by omega
      rw [hcellmap j hj']
      exact ((hlocal j hj').mp (h j hj')).2
  · rintro ⟨hh,hc⟩ j hj
    apply (hlocal j hj).mpr
    constructor
    · rw [hh,hheadmap j hj,hmvdefault j hj]
    · rw [hc,hcellmap j hj]

def LiveBundle (k : Kind) (q b n T i s h a : Nat) (work : List Nat) (E W F : Bits) : Prop :=
  let r:=rowIndex k s a work
  Eval listModel (digitEnv q b n T i work) (traceStrings E W F) (readWorkFormula k) ∧
  Eval listModel (stepEnv q b n T i r 0) (traceStrings E W F) (nextStateFormula k) ∧
  Eval listModel (stepEnv q b n T i r h) (traceStrings E W F) (nextInputFormula k) ∧
  Eval listModel (stepEnv q b n T i r 0) (traceStrings E W F) (nextWorkFormula k) ∧
  Eval listModel (stepEnv q b n T i r 0) (traceStrings E W F) (nextOutputFormula k)

def LiveN (k : Kind) (q b n T i s : Nat) (E W F : Bits) : Prop :=
  ∃ h≤n+1,bitAt W (inputAtN k q b n T i h) ∧
    ∃ a≤3,Eval listModel (inputEnv q b n T h a) (traceStrings E W F) rawInputSymbol ∧
      (if k=.search then ∃ v0≤2,∃ v1≤2,LiveBundle k q b n T i s h a [v0,v1] E W F
       else ∃ v0≤2,∃ v1≤2,∃ v2≤2,∃ v3≤2,∃ v4≤2,LiveBundle k q b n T i s h a [v0,v1,v2,v3,v4] E W F)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem literal_live_bundle (k : Kind) (q b n T i s : Nat) (E W F : Bits) :
    LiveAt k q b n T i s E W F ↔ LiveN k q b n T i s E W F := by
  cases k <;> simp [LiveAt,LiveN,LiveBundle,dynLiveStep,dynInputSymbol,withDigits,dynScanRow,
    dynReadWork,dynNextState,dynNextInput,dynNextWork,dynNextOutput,readWorkFormula,nextStateFormula,nextInputFormula,
    nextWorkFormula,nextOutputFormula,fixedConj,List.range,List.range.loop,rowIndex,scanCode,rawInputSymbol,
    Eval,evalTerm,listModel,rowEnv,stepEnv,inputEnv,digitEnv,traceStrings,free,push,eq,le,lt,bit,
    NativeFormula.and,NativeFormula.or,NativeFormula.not,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,
    all,existsN,imp,iff,twoBitValue,sameBit,moveRelation,leftMove,inputMoveRelation,
    dynCodeRow,dynAction,dynState,dynIn,dynHead,dynCell,dynOutLen,dynOutBit,dynBase,dynRowSize,dynOutBase,
    dynCellBase,dynHeadBase,dynT,dynB,dynN,dynQ,dynK,dynRankSize,rankAddr,bitAt,inputAtN,rowBaseN,tapes,fields,scans,
    Nat.add_assoc]

theorem fixed_digits_2 (P : List Nat→Prop) :
    (∃ a≤2,∃ b≤2,P [a,b]) ↔ ∃ w : List Nat,w.length=2 ∧ (∀ x∈w,x<3) ∧ P w := by
  constructor
  · rintro ⟨a,ha,b,hb,hp⟩
    exact ⟨[a,b],rfl,by simp;omega,hp⟩
  · rintro ⟨w,hl,hv,hp⟩
    cases w with
    | nil => simp at hl
    | cons a w =>
      cases w with
      | nil => simp at hl
      | cons b w =>
        have he : w=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl;omega)
        subst w
        exact ⟨a,by have := hv a (by simp);omega,b,by have := hv b (by simp);omega,hp⟩

theorem fixed_digits_5 (P : List Nat→Prop) :
    (∃ a≤2,∃ b≤2,∃ c≤2,∃ d≤2,∃ e≤2,P [a,b,c,d,e]) ↔
      ∃ w : List Nat,w.length=5 ∧ (∀ x∈w,x<3) ∧ P w := by
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,d,hd,e,he,hp⟩
    exact ⟨[a,b,c,d,e],rfl,by simp;omega,hp⟩
  · rintro ⟨w,hl,hv,hp⟩
    cases w with
    | nil => simp at hl
    | cons a w =>
      cases w with
      | nil => simp at hl
      | cons b w =>
        cases w with
        | nil => simp at hl
        | cons c w =>
          cases w with
          | nil => simp at hl
          | cons d w =>
            cases w with
            | nil => simp at hl
            | cons e w =>
              have he : w=[] := List.eq_nil_of_length_eq_zero (by simp only [List.length_cons] at hl;omega)
              subst w
              exact ⟨a,by have := hv a (by simp);omega,b,by have := hv b (by simp);omega,
                c,by have := hv c (by simp);omega,d,by have := hv d (by simp);omega,
                e,by have := hv e (by simp);omega,hp⟩

theorem liveN_list (k : Kind) (q b n T i s : Nat) (E W F : Bits) :
    LiveN k q b n T i s E W F ↔
    ∃ h≤n+1,bitAt W (inputAtN k q b n T i h) ∧
      ∃ a≤3,Eval listModel (inputEnv q b n T h a) (traceStrings E W F) rawInputSymbol ∧
      ∃ work : List Nat,work.length=tapes k ∧ (∀ v∈work,v<3) ∧ LiveBundle k q b n T i s h a work E W F := by
  unfold LiveN
  cases k <;> simp only [if_pos rfl,if_true,show Kind.decision≠Kind.search by decide,if_false,tapes,
    fixed_digits_2,fixed_digits_5]
  all_goals constructor
  all_goals rintro ⟨h,hh,hb,a,ha,hins,hw⟩
  all_goals refine ⟨h,hh,hb,a,ha,hins,?_⟩
  · exact (fixed_digits_2 _).mp hw
  · exact (fixed_digits_2 _).mpr hw
  · exact (fixed_digits_5 _).mp hw
  · exact (fixed_digits_5 _).mpr hw

theorem packed_encoded_input {k : Kind} {q n T i : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) (ht : i≤T) {c : Config}
    (hc : Z.getD i dummyWire=encodeWire k q n T c) {h : Nat} (hh : h≤n+1) :
    bitAt (packTrace k q n T R Z) (inputAtN k q (width q) n T i h) ↔ h=c.inputHead := by
  unfold bitAt inputAtN
  rw [rowBaseN_exact,← show stateWidth q=q+2 from rfl,packed_input_bit hg ht hh,hc]
  change (oneHot (n+2) c.inputHead).getD h false=true ↔ _
  rw [oneHot_get (by omega)];simp

theorem live_bundle_actual {k : Kind} {C : Code} {E F : Bits} {T i : Nat}
    {R : List Bits} {Z : List WireRow} {c c' : Config}
    (hp : parseMarked k E=some C) (hg : (packedCodec k C.q F.length T).good (R,Z)) (ht : i<T)
    (hR : RankOK C.q (width C.q) R)
    (hpre : rankPrefix C.q (width C.q) (packTrace k C.q F.length T R Z)=some R)
    (hc : Z.getD i dummyWire=encodeWire k C.q F.length T c)
    (hc' : Z.getD (i+1) dummyWire=encodeWire k C.q F.length T c')
    (hi : Inv k (some C) F T i c) (hi' : Inv k (some C) F T (i+1) c')
    (hd : k=.decision→c.output=[])(hd' : k=.decision→c'.output=[])
    (hlive : c.state<C.q) :
    LiveN k C.q (width C.q) F.length T i c.state E (packTrace k C.q F.length T R Z) (mark F) ↔
      c'=applyRow k F c (actualRule k C F c) := by
  rw [liveN_list]
  let W:=packTrace k C.q F.length T R Z
  let work:=scannedWork k c
  let a:=inputSymbol F c.inputHead
  let r:=rowIndex k c.state a work
  let row:=C.rows.getD r (defaultRow C.q)
  have hworklen : work.length=tapes k := by simp [work,scannedWork]
  have hworkvalid : ∀ v∈work,v<3 := inv_scanned hi
  have ha : a<4 := inputSymbol_bound _ _
  have hr : r<C.rows.length := by
    rw [(parseMarked_rows hp).1]
    exact rowIndex_bound k C.q c.state a work hlive ha hworklen hworkvalid
  have hrule : actualRule k C F c=row := rfl
  have hlocal : LiveBundle k C.q (width C.q) F.length T i c.state c.inputHead a work E W (mark F) ↔
      c'=applyRow k F c row := by
    unfold LiveBundle
    change (Eval listModel (digitEnv C.q (width C.q) F.length T i work) (traceStrings E W (mark F)) (readWorkFormula k) ∧
      Eval listModel (stepEnv C.q (width C.q) F.length T i r 0) (traceStrings E W (mark F)) (nextStateFormula k) ∧
      Eval listModel (stepEnv C.q (width C.q) F.length T i r c.inputHead) (traceStrings E W (mark F)) (nextInputFormula k) ∧
      Eval listModel (stepEnv C.q (width C.q) F.length T i r 0) (traceStrings E W (mark F)) (nextWorkFormula k) ∧
      Eval listModel (stepEnv C.q (width C.q) F.length T i r 0) (traceStrings E W (mark F)) (nextOutputFormula k)) ↔ _
    have hin : c.inputHead≤F.length+1 := hi.2.1
    rw [literal_read_work_actual hg (show i≤T by omega) hc hi hworklen,
      literal_next_state_actual hp hr hg ht hR hpre hc' hi',
      literal_next_input_actual hp hr hg ht hin hc' hi',
      literal_next_work_actual hp hr hg ht hc hc' hi hi']
    have hmv : row.actions.getD (tapes k) 1=row.actions.getD (tapes k) 0 := by
      have hrow := (parseMarked_rows hp).2 row (getD_mem (d:=defaultRow C.q) hr)
      have hfield : tapes k<fields k := by cases k <;> decide
      have hh : tapes k<row.actions.length := by rw [hrow.2.1];exact hfield
      simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
    have hout : Eval listModel (stepEnv C.q (width C.q) F.length T i r 0) (traceStrings E W (mark F)) (nextOutputFormula k) ↔
        c'.output=(applyRow k F c row).output := by
      cases k with
      | decision =>
        have h1:=hd rfl
        have h2:=hd' rfl
        simp [h1,h2,applyRow,appendAction,literal_decision_output]
      | search =>
        have he := literal_output_actual hp hr hg ht hc hc' hi hi'
        simpa [W,row,applyRow,tapes] using he
    rw [hout]
    have hs : (applyRow k F c row).state=row.dest := rfl
    have hin' : (applyRow k F c row).inputHead=moveInput F.length c.inputHead (row.actions.getD (tapes k) 0) := by
      simp only [applyRow,hmv]
    change (_ ∧ c'.state=row.dest ∧ c'.inputHead=moveInput F.length c.inputHead (row.actions.getD (tapes k) 0) ∧ _) ↔ _
    rw [← hs,← hin']
    constructor
    · rintro ⟨_,hstate,hinput,⟨hh,hcells⟩,ho⟩
      cases c'; cases h : applyRow k F c row
      rw [h] at hstate hinput hh hcells ho
      simp only [Config.mk.injEq]
      exact ⟨hstate,hinput,hh,hcells,ho⟩
    · intro he
      exact ⟨rfl,congrArg Config.state he,congrArg Config.inputHead he,
        ⟨congrArg Config.workHeads he,congrArg Config.workCells he⟩,congrArg Config.output he⟩
  constructor
  · rintro ⟨h,hh,hb,v,hv,hins,w,hw,hvalid,bundle⟩
    have he := (packed_encoded_input hg (show i≤T by omega) hc hh).mp hb
    subst h
    have hv' := (literal_input_symbol C.q (width C.q) T c.inputHead v E W F hh).mp hins
    change v=a at hv'
    subst v
    have hread := (literal_read_work_actual (E:=E) hg (show i≤T by omega) hc hi hw).mp bundle.1
    change w=work at hread
    subst w
    exact (hlocal.mp bundle).trans (by rw [hrule])
  · intro h
    have hb := (hlocal.mpr (h.trans (by rw [hrule])))
    exact ⟨c.inputHead,hi.2.1,(packed_encoded_input hg (show i≤T by omega) hc hi.2.1).mpr rfl,
      a,by omega,(literal_input_symbol C.q (width C.q) T c.inputHead a E W F hi.2.1).mpr rfl,
      work,hworklen,hworkvalid,hb⟩

theorem literal_live_actual {k : Kind} {C : Code} {E F : Bits} {T i : Nat}
    {R : List Bits} {Z : List WireRow} {c c' : Config}
    (hp : parseMarked k E=some C) (hg : (packedCodec k C.q F.length T).good (R,Z)) (ht : i<T)
    (hR : RankOK C.q (width C.q) R)
    (hpre : rankPrefix C.q (width C.q) (packTrace k C.q F.length T R Z)=some R)
    (hc : Z.getD i dummyWire=encodeWire k C.q F.length T c)
    (hc' : Z.getD (i+1) dummyWire=encodeWire k C.q F.length T c')
    (hi : Inv k (some C) F T i c) (hi' : Inv k (some C) F T (i+1) c')
    (hd : k=.decision→c.output=[])(hd' : k=.decision→c'.output=[])
    (hlive : c.state<C.q) :
    LiveAt k C.q (width C.q) F.length T i c.state E (packTrace k C.q F.length T R Z) (mark F) ↔
      c'=step k (some C) F c := by
  rw [literal_live_bundle,live_bundle_actual hp hg ht hR hpre hc hc' hi hi' hd hd' hlive,step,if_pos hlive]

theorem literal_step_actual {k : Kind} {C : Code} {E F : Bits} {T i : Nat}
    {R : List Bits} {Z : List WireRow} {c c' : Config}
    (hp : parseMarked k E=some C) (hg : (packedCodec k C.q F.length T).good (R,Z)) (ht : i<T)
    (hR : RankOK C.q (width C.q) R)
    (hpre : rankPrefix C.q (width C.q) (packTrace k C.q F.length T R Z)=some R)
    (hc : Z.getD i dummyWire=encodeWire k C.q F.length T c)
    (hc' : Z.getD (i+1) dummyWire=encodeWire k C.q F.length T c')
    (hi : Inv k (some C) F T i c) (hi' : Inv k (some C) F T (i+1) c')
    (hd : k=.decision→c.output=[])(hd' : k=.decision→c'.output=[]) :
    Eval listModel (rowEnv C.q (width C.q) F.length T i) (traceStrings E (packTrace k C.q F.length T R Z) (mark F))
      (rawStep k) ↔ c'=step k (some C) F c := by
  by_cases hlive : c.state<C.q
  · rw [literal_step_split]
    have hstate : ∀ v≤C.q+1,
        bitAt (packTrace k C.q F.length T R Z) (rowBaseN k C.q (width C.q) F.length T i+v) ↔ v=c.state := by
      intro v hv
      unfold bitAt
      rw [rowBaseN_exact,packed_state_bit hg (show i≤T by omega) hv,hc]
      change (oneHot (C.q+2) c.state).getD v false=true ↔ _
      rw [oneHot_get (by omega)];simp
    constructor
    · rintro ⟨v,hv,hb,hl,hf⟩
      have he := (hstate v hv).mp hb
      subst v
      exact (literal_live_actual hp hg ht hR hpre hc hc' hi hi' hd hd' hlive).mp (hl hlive)
    · intro he
      exact ⟨c.state,hi.1,(hstate _ hi.1).mpr rfl,
        fun _=>(literal_live_actual hp hg ht hR hpre hc hc' hi hi' hd hd' hlive).mpr he,
        fun hn=>False.elim (by omega)⟩
  · exact literal_terminal_step_config hg ht hi hi' hd hd' hc hc' (by omega) E

theorem wire_shape_step_actual {k : Kind} {C : Code} {E F : Bits} {T i : Nat}
    {R : List Bits} {Z : List WireRow}
    (hp : parseMarked k E=some C) (hg : (packedCodec k C.q F.length T).good (R,Z)) (ht : i<T)
    (hR : RankOK C.q (width C.q) R)
    (hpre : rankPrefix C.q (width C.q) (packTrace k C.q F.length T R Z)=some R)
    (h0 : WireShape k C.q F.length T i (Z.getD i dummyWire))
    (h1 : WireShape k C.q F.length T (i+1) (Z.getD (i+1) dummyWire)) :
    ∃ c c',decodeWire k C.q F.length T (Z.getD i dummyWire)=some c ∧
      decodeWire k C.q F.length T (Z.getD (i+1) dummyWire)=some c' ∧
      (Eval listModel (rowEnv C.q (width C.q) F.length T i)
          (traceStrings E (packTrace k C.q F.length T R Z) (mark F)) (rawStep k) ↔
        c'=step k (some C) F c) := by
  obtain ⟨c,hd,henc,hinv,ho⟩ := wire_shape_canonical (row_good hg dummyWire (show i≤T by omega)) h0
  obtain ⟨c',hd',henc',hinv',ho'⟩ := wire_shape_canonical (row_good hg dummyWire (show i+1≤T by omega)) h1
  exact ⟨c,c',hd,hd',literal_step_actual hp hg ht hR hpre henc henc' hinv hinv' ho ho'⟩

theorem oneHot_shape (m v : Nat) (hv : v≤m) : HotAt (oneHot (m+1) v) 0 m v := by
  apply (hotAt_decode (oneHot_length _ _)).mpr
  exact decodeHot_exact.mpr ⟨by omega,rfl⟩

theorem invariant_wire_shape {k : Kind} {C : Code} {F : Bits} {T i : Nat} {c : Config}
    (hi : Inv k (some C) F T i c) (ht : i≤T) :
    WireShape k C.q F.length T i (encodeWire k C.q F.length T c) := by
  obtain ⟨hs,hin,hhl,hhead,hcl,hcells,ho⟩:=hi
  have hstate : HotAt (encodeWire k C.q F.length T c).state 0 (C.q+1) c.state :=
    oneHot_shape _ _ hs
  have hinput : HotAt (encodeWire k C.q F.length T c).inputHead 0 (F.length+1) c.inputHead :=
    oneHot_shape _ _ hin
  refine ⟨⟨_,hstate⟩,⟨_,hinput⟩,?_,?_⟩
  · intro j hj
    have hho : c.workHeads.getD j 0≤i := hhead _ (getD_mem (by omega))
    have hhot : HotAt ((encodeWire k C.q F.length T c).workHeads.getD j []) 0 T (c.workHeads.getD j 0) := by
      change HotAt ((c.workHeads.map (oneHot (T+1))).getD j []) 0 T _
      rw [getD_map_in _ _ 0 [] (by omega)]
      exact oneHot_shape _ _ (by omega)
    refine ⟨⟨_,hho,hhot⟩,?_⟩
    intro x hx
    have hval:=hcells (c.workCells.getD j []) (getD_mem (by omega))
    have hx' : x<(c.workCells.getD j []).length := by have := hval.1;omega
    have ha := hval.2 _ (getD_mem (d:=0) hx')
    refine ⟨(c.workCells.getD j []).getD x 0,by omega,?_⟩
    change PairAt (((c.workCells.map (fun xs=>xs.map (beBits 2))).getD j []).getD x []) 0 _
    rw [getD_map_in _ _ [] [] (by omega),getD_map_in _ _ 0 [] hx']
    exact (pairAt_decode (beBits_length _ _)).mpr (decodeTrit_encode _ ha)
  · cases k with
    | decision => trivial
    | search =>
      refine ⟨c.output.length,ho,oneHot_shape _ _ (by omega),?_⟩
      intro j hj hle
      unfold bitAt
      change ¬(c.output++List.replicate (T+1-c.output.length) false).getD j false=true
      have he : j=c.output.length+(j-c.output.length) := by omega
      rw [he,append_getD_right]
      simp [List.getD_eq_getElem?_getD,List.getElem?_replicate]
      split <;> rfl

def BoundRef : E := fun d=>.var (d-1)

theorem bound_shape_rebase (k : Kind) (q b n T i : Nat) (E W F : Bits) :
    Eval listModel (push i (dynamicEnv q b n T)) (traceStrings E W F) (dynShape k BoundRef 1) ↔
    Eval listModel (rowEnv q b n T i) (fun _=>W) (rawShapeFormula k) := by
  cases k <;> simp [BoundRef,rawShapeFormula,dynShape,hotExists,hotAccess,twoBitValue,Eval,evalTerm,listModel,
    dynamicEnv,rowEnv,traceStrings,all,existsN,free,eq,le,lt,bit,NativeFormula.and,NativeFormula.or,NativeFormula.not,
    imp,iff,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,push,
    dynIn,dynState,dynHead,dynCell,dynOutLen,dynOutBit,dynBase,dynRowSize,dynOutBase,dynCellBase,
    dynHeadBase,dynT,dynB,dynN,dynQ,dynK,dynRankSize,tapes,Nat.add_assoc]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 12000000 in
theorem bound_step_rebase (k : Kind) (q b n T i : Nat) (E W F : Bits) :
    Eval listModel (push i (dynamicEnv q b n T)) (traceStrings E W F) (dynStep k BoundRef 1) ↔
    Eval listModel (rowEnv q b n T i) (traceStrings E W F) (rawStep k) := by
  cases k <;> simp [BoundRef,rawStep,dynStep,dynLiveStep,dynInputSymbol,withDigits,dynScanRow,
    dynReadWork,dynNextState,dynNextInput,dynNextWork,dynNextOutput,fixedConj,List.range,List.range.loop,
    Eval,evalTerm,listModel,dynamicEnv,rowEnv,traceStrings,free,push,eq,le,lt,bit,
    NativeFormula.and,NativeFormula.or,NativeFormula.not,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,
    all,existsN,imp,iff,twoBitValue,sameBit,moveRelation,leftMove,inputMoveRelation,
    dynCodeRow,dynAction,dynState,dynIn,dynHead,dynCell,dynOutLen,dynOutBit,dynBase,dynRowSize,dynOutBase,
    dynCellBase,dynHeadBase,dynT,dynB,dynN,dynQ,dynK,dynRankSize,rankAddr,tapes,fields,scans,Nat.add_assoc]

theorem dynamic_body_local (k : Kind) (q n T : Nat) (E W F : Bits) :
    Eval listModel (dynamicEnv q (width q) n T) (traceStrings E W F) (dynamicBodyFormula k) ↔
    F.length=n+1 ∧ bitAt F n ∧
      W.length=(q+2)*width q+(T+1)*(wireCodec k q n T).size+1 ∧
      bitAt W ((q+2)*width q+(T+1)*(wireCodec k q n T).size) ∧
      Eval listModel (dynamicEnv q (width q) n T) (traceStrings E W F) (rawInitial k) ∧
      (∀ i≤T,Eval listModel (rowEnv q (width q) n T i) (fun _=>W) (rawShapeFormula k)) ∧
      (∀ i<T,Eval listModel (rowEnv q (width q) n T i) (traceStrings E W F) (rawStep k)) := by
  have hnorm : Eval listModel (dynamicEnv q (width q) n T) (traceStrings E W F) (dynamicBodyFormula k) ↔
    F.length=n+1 ∧ bitAt F n ∧
      W.length=(q+2)*width q+(T+1)*(wireCodec k q n T).size+1 ∧
      bitAt W ((q+2)*width q+(T+1)*(wireCodec k q n T).size) ∧
      Eval listModel (dynamicEnv q (width q) n T) (traceStrings E W F) (rawInitial k) ∧
      (∀ i≤T,Eval listModel (push i (dynamicEnv q (width q) n T)) (traceStrings E W F) (dynShape k BoundRef 1)) ∧
      (∀ i≤T,i≤T→i≠T→Eval listModel (push i (dynamicEnv q (width q) n T)) (traceStrings E W F) (dynStep k BoundRef 1)) := by
    simp [dynamicBodyFormula,BoundRef,rawInitial,Eval,evalTerm,listModel,dynamicEnv,traceStrings,
      NativeFormula.and,eq,len,bit,lt,imp,all,free,add,mul,zero,one,succ,numeral,eval_natTerm_expanded,push,
      dynRankSize,dynQ,dynB,dynN,dynT,bitAt,dynRowSize_exact,Nat.add_assoc]
    intro hflen hfbit
    change
      ((W.length=(q+2)*width q+((T+1)*(show Nat from evalTerm listModel (dynamicEnv q (width q) n T) (traceStrings E W F) (dynRowSize k 0))+1)) ∧
        bitAt W ((q+2)*width q+(T+1)*(show Nat from evalTerm listModel (dynamicEnv q (width q) n T) (traceStrings E W F) (dynRowSize k 0))) ∧
        Eval listModel (dynamicEnv q (width q) n T) (traceStrings E W F) (rawInitial k) ∧
        (∀ i≤T,Eval listModel (push i (dynamicEnv q (width q) n T)) (traceStrings E W F) (dynShape k BoundRef 1)) ∧
        (∀ i≤T,i≠T→Eval listModel (push i (dynamicEnv q (width q) n T)) (traceStrings E W F) (dynStep k BoundRef 1))) ↔ _
    rw [dynRowSize_exact k q (width q) n T (traceStrings E W F)]
    rfl

  rw [hnorm]
  simp only [bound_shape_rebase,bound_step_rebase]
  constructor
  · rintro ⟨hf,hfb,hw,hwb,h0,hs,hstep⟩
    exact ⟨hf,hfb,hw,hwb,h0,hs,fun i hi=>hstep i (by omega) (by omega) (by omega)⟩
  · rintro ⟨hf,hfb,hw,hwb,h0,hs,hstep⟩
    exact ⟨hf,hfb,hw,hwb,h0,hs,fun i hi hi' hn=>hstep i (by omega)⟩

theorem chain_indexed (f : Config→Config) (cs : List Config) (d : Config) :
    Chain f cs ↔ ∀ i,i+1<cs.length → cs.getD (i+1) d=f (cs.getD i d) := by
  induction cs with
  | nil => simp [Chain]
  | cons a cs ih =>
    cases cs with
    | nil => simp [Chain]
    | cons b bs =>
      constructor
      · rintro ⟨hab,hchain⟩ i hi
        cases i with
        | zero => simpa using hab
        | succ i =>
          simp only [List.getD_cons_succ]
          exact ih.mp hchain i (by simp at hi ⊢;omega)
      · intro hh
        refine ⟨by simpa using hh 0 (by simp),?_⟩
        apply ih.mpr
        intro i hi
        have h := hh (i+1) (by simp at hi ⊢;omega)
        simpa only [List.getD_cons_succ] using h

theorem rank_prefix_pack {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) :
    rankPrefix q (width q) (packTrace k q n T R Z)=some R := by
  let A:=listCodec (bitsCodec (width q)) (q+2)
  let B:=listCodec (wireCodec k q n T) (T+1)
  have hA : (A.encode R).length=(q+2)*width q := by
    rw [A.encode_size _ hg.1];simp [A,listCodec_size,bitsCodec]
  unfold rankPrefix
  change A.decode ((A.encode R++B.encode Z++[true]).take ((q+2)*width q))=some R
  rw [← hA,List.append_assoc,List.take_left]
  exact (A.exact_decode _ _).mpr ⟨hg.1,rfl⟩

theorem packed_length_marker {k : Kind} {q n T : Nat} {R : List Bits} {Z : List WireRow}
    (hg : (packedCodec k q n T).good (R,Z)) :
    (packTrace k q n T R Z).length=(q+2)*width q+(T+1)*(wireCodec k q n T).size+1 ∧
    bitAt (packTrace k q n T R Z) ((q+2)*width q+(T+1)*(wireCodec k q n T).size) := by
  have hs := (packedCodec k q n T).encode_size _ hg
  rw [show (packedCodec k q n T).size=(q+2)*width q+(T+1)*(wireCodec k q n T).size by simp [packedCodec,pairCodec,listCodec_size,bitsCodec]] at hs
  unfold packTrace mark bitAt
  constructor
  · simp [hs]
  · rw [← hs]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]

/-- Full dynamic old-language body on an actual geometrically packed word,
iff the native supplied checker returns true, for a legal marked table
and its genuine rank layout. -/
theorem dynamic_body_packed_exact {k : Kind} {C : Code} {E F : Bits} {T : Nat}
    {R : List Bits} {Z : List WireRow}
    (hp : parseMarked k E=some C) (hg : (packedCodec k C.q F.length T).good (R,Z))
    (hR : RankOK C.q (width C.q) R) :
    Eval listModel (dynamicEnv C.q (width C.q) F.length T)
      (traceStrings E (packTrace k C.q F.length T R Z) (mark F)) (dynamicBodyFormula k) ↔
    checkWireTrace k E (mark F) T R Z=true := by
  rw [dynamic_body_local,wireTrace_exact (unmark_mark F),traceMachine_valid hp]
  change _ ↔ RankOK C.q (width C.q) R ∧ ∃ cs,decodeList (decodeWire k C.q F.length T) Z=some cs ∧
    RowsSem k (some C) F T cs
  let d:=initial k (some C) T
  have hZ := ((listCodec_good (wireCodec k C.q F.length T) (T+1) Z).mp hg.2).1
  have hpre:=rank_prefix_pack hg
  constructor
  · rintro ⟨_,_,_,_,hinit,hshape,hstep⟩
    obtain ⟨cs,hcs⟩ := all_literal_shapes_decode hg hshape
    have hcslen : cs.length=T+1 := (decodeList_length hcs).symm.trans hZ
    have hdec : ∀ j≤T,decodeWire k C.q F.length T (Z.getD j dummyWire)=some (cs.getD j d) :=
      fun j hj=>decodeList_nth hcs dummyWire d (by omega)
    have hsh : ∀ j≤T,WireShape k C.q F.length T j (Z.getD j dummyWire) :=
      fun j hj=>(literal_shape_wire hg hj).mp (hshape j hj)
    have hinit0 := (literal_initial_actual hg hp (hsh 0 (by omega))).mp hinit
    have hfirst : cs.getD 0 d=d := Option.some.inj ((hdec 0 (by omega)).symm.trans hinit0)
    have hhead : cs.head?=some d := by
      have hh : 0<cs.length := by omega
      rw [List.head?_eq_getElem?,List.getElem?_eq_getElem hh]
      have h0 : cs.getD 0 d=cs[0] := by simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hh]
      rw [← h0,hfirst]
    have hchain : Chain (step k (some C) F) cs := by
      apply (chain_indexed _ cs d).mpr
      intro i hi
      have ht : i<T := by omega
      obtain ⟨c,c',hd,hd',he⟩ := wire_shape_step_actual hp hg ht hR hpre (hsh i (by omega)) (hsh (i+1) (by omega))
      have h0 : c=cs.getD i d := Option.some.inj (hd.symm.trans (hdec i (by omega)))
      have h1 : c'=cs.getD (i+1) d := Option.some.inj (hd'.symm.trans (hdec (i+1) (by omega)))
      rw [← h0,← h1]
      exact he.mp (hstep i ht)
    exact ⟨hR,cs,hcs,hcslen,hhead,hchain⟩
  · rintro ⟨_,cs,hcs,hrows⟩
    have hcheck := (checkRows_exact k (some C) F T cs).mpr hrows
    have hinv : ∀ j≤T,Inv k (some C) F T j (cs.getD j d) := checked_trace_inv hp hcheck
    have hdec : ∀ j≤T,decodeWire k C.q F.length T (Z.getD j dummyWire)=some (cs.getD j d) :=
      fun j hj=>decodeList_nth hcs dummyWire d (by omega)
    have henc : ∀ j≤T,Z.getD j dummyWire=encodeWire k C.q F.length T (cs.getD j d) :=
      fun j hj=>decodeWire_canonical (hdec j hj)
    have hdout : ∀ j≤T,k=.decision→(cs.getD j d).output=[] := by
      intro j hj hk
      subst k
      obtain ⟨tail,he⟩ := List.head?_eq_some_iff.mp hrows.2.1
      have hm : cs.getD j d∈cs := getD_mem (by have := hrows.1;omega)
      rw [he] at hm ⊢
      exact decision_chain_empty (by simpa only [he] using hrows.2.2) rfl _ hm
    have hsh : ∀ j≤T,WireShape k C.q F.length T j (Z.getD j dummyWire) := by
      intro j hj
      rw [henc j hj]
      exact invariant_wire_shape (hinv j hj) hj
    have hf : (mark F).length=F.length+1 ∧ bitAt (mark F) F.length := by
      unfold mark bitAt
      simp [List.getD_eq_getElem?_getD,List.getElem?_append_right]
    have hlen := packed_length_marker hg
    refine ⟨hf.1,hf.2,hlen.1,hlen.2,?_,?_,?_⟩
    · apply (literal_initial_actual hg hp (hsh 0 (by omega))).mpr
      rw [hdec 0 (by omega)]
      have h0 : cs.getD 0 d=d := by
        simp [List.getD_eq_getElem?_getD,← List.head?_eq_getElem?,hrows.2.1,d]
      rw [h0]
    · intro j hj
      exact (literal_shape_wire hg hj).mpr (hsh j hj)
    · intro i hi
      apply (literal_step_actual hp hg hi hR hpre (henc i (by omega)) (henc (i+1) (by omega))
        (hinv i (by omega)) (hinv (i+1) (by omega)) (hdout i (by omega)) (hdout (i+1) (by omega))).mpr
      exact (chain_indexed _ cs d).mp hrows.2.2 i (by have := hrows.1;omega)

theorem static_rebase (k : Kind) (q b n T : Nat) (E W F : Bits) :
    Eval listModel (dynamicEnv q b n T) (traceStrings E W F) (staticFormula k) ↔
    Eval listModel (bodyEnv q b) (fun i=>if i=0 then E else W) (staticFormula k) := by
  apply formula_local _ (staticFormula_scoped k)
  · intro j hj
    have hj' : j=0∨j=1 := by omega
    rcases hj' with rfl|rfl <;> rfl
  · intro j hj
    have hj' : j=0∨j=1 := by omega
    rcases hj' with rfl|rfl <;> rfl

def CodecTotal {α : Type} (A : Codec α) : Prop := ∀ w, w.length=A.size→∃ a,A.decode w=some a

theorem bitsCodec_total (n : Nat) : CodecTotal (bitsCodec n) := by
  intro w hw
  exact ⟨w,by simp [bitsCodec,show w.length=n from hw]⟩

theorem pairCodec_total {α β : Type} {A : Codec α} {B : Codec β}
    (ha : CodecTotal A) (hb : CodecTotal B) : CodecTotal (pairCodec A B) := by
  intro w hw
  change w.length=A.size+B.size at hw
  obtain ⟨a,hda⟩:=ha (w.take A.size) (by simp [hw,Nat.min_eq_left])
  obtain ⟨b,hdb⟩:=hb (w.drop A.size) (by simp [hw])
  exact ⟨(a,b),by simp [pairCodec,hda,hdb]⟩

theorem listCodec_total {α : Type} {A : Codec α} (ha : CodecTotal A) (n : Nat) :
    CodecTotal (listCodec A n) := by
  induction n with
  | zero =>
    intro w hw
    have he : w=[] := List.eq_nil_of_length_eq_zero hw
    exact ⟨[],by simp [he,listCodec,nilCodec]⟩
  | succ n ih =>
    intro w hw
    change w.length=A.size+(listCodec A n).size at hw
    obtain ⟨a,hda⟩:=ha (w.take A.size) (by simp [hw,Nat.min_eq_left])
    obtain ⟨b,hdb⟩:=ih (w.drop A.size) (by simp [hw])
    exact ⟨a::b,by simp [listCodec,consCodec,hda,hdb]⟩

theorem wireCodec_total (k : Kind) (q n T : Nat) : CodecTotal (wireCodec k q n T) := by
  intro w hw
  have htotal : CodecTotal (tupleCodec k q n T) := by
    unfold tupleCodec
    repeat' first | apply pairCodec_total | apply listCodec_total | apply bitsCodec_total
  obtain ⟨a,ha⟩:=htotal w hw
  exact ⟨wireStruct a,by simp [wireCodec,isoCodec,ha]⟩

theorem packedCodec_total (k : Kind) (q n T : Nat) : CodecTotal (packedCodec k q n T) :=
  pairCodec_total (listCodec_total (bitsCodec_total _) _) (listCodec_total (wireCodec_total _ _ _ _) _)

theorem marked_word_packed {k : Kind} {q n T : Nat} {W : Bits}
    (hw : W.length=(q+2)*width q+(T+1)*(wireCodec k q n T).size+1)
    (hb : bitAt W ((q+2)*width q+(T+1)*(wireCodec k q n T).size)) :
    ∃ R Z,(packedCodec k q n T).good (R,Z) ∧ W=packTrace k q n T R Z := by
  let size:=(packedCodec k q n T).size
  have hs : size=(q+2)*width q+(T+1)*(wireCodec k q n T).size := by
    simp [size,packedCodec,pairCodec,listCodec_size,bitsCodec]
  have hlen : W.length=size+1 := by omega
  have hb' : W.getD size false=true := by simpa [bitAt,hs] using hb
  have he : W=mark (W.take size) := by
    apply bits_eq_of_getD (by simp [mark,hlen,Nat.min_eq_left])
    intro j hj
    by_cases hj' : j<size
    · unfold mark
      rw [append_getD_left _ _ _ (by simp [hlen,Nat.min_eq_left];omega),getD_take _ _ hj']
    · have he : j=size := by omega
      subst j
      unfold mark
      have ht : (W.take size).length=size := by simp [hlen,Nat.min_eq_left]
      have hlast := append_getD_right (W.take size) [true] false 0
      simp only [Nat.add_zero,List.getD_cons_zero] at hlast
      rw [ht] at hlast
      rw [hlast,hb']
  obtain ⟨⟨R,Z⟩,hd⟩ := packedCodec_total k q n T (W.take size) (by simp [hlen,Nat.min_eq_left,size])
  obtain ⟨hg,he'⟩ := ((packedCodec k q n T).exact_decode _ _).mp hd
  exact ⟨R,Z,hg,he.trans (by rw [← he'];rfl)⟩

theorem valid_native_formula_exact {k : Kind} {C : Code} {E F W : Bits} {T : Nat}
    (hp : parseMarked k E=some C) :
    Eval listModel (dynamicEnv C.q (width C.q) F.length T) (traceStrings E W (mark F)) (validNativeTraceFormula k) ↔
    checkPackedTrace k E (mark F) T W=true := by
  unfold validNativeTraceFormula
  simp only [Eval]
  rw [static_rebase,staticFormula_exact]
  constructor
  · rintro ⟨⟨C',R,hpc,hq,hpre,hR⟩,hdyn⟩
    have he : C'=C := Option.some.inj (hpc.symm.trans hp)
    subst C'
    have hbody := (dynamic_body_local k C.q F.length T E W (mark F)).mp hdyn
    obtain ⟨R',Z,hg,he⟩ := marked_word_packed hbody.2.2.1 hbody.2.2.2.1
    subst W
    have hr : R'=R := Option.some.inj ((rank_prefix_pack hg).symm.trans hpre)
    subst R'
    apply (checkPacked_exact (unmark_mark F)).mpr
    rw [traceMachine_valid hp]
    exact ⟨R,Z,hg,rfl,(dynamic_body_packed_exact hp hg hR).mp hdyn⟩
  · intro h
    obtain ⟨R,Z,hg,he,hw⟩ := (checkPacked_exact (unmark_mark F)).mp h
    rw [traceMachine_valid hp] at hg he
    subst W
    have hR := ((wireTrace_exact (unmark_mark F)).mp hw).1
    rw [traceMachine_valid hp] at hR
    exact ⟨⟨C,R,hp,rfl,rank_prefix_pack hg,hR⟩,(dynamic_body_packed_exact hp hg hR).mpr hw⟩


#print axioms literal_next_work_bits
#print axioms nat_list_eq_of_getD
#print axioms getD_set_in
#print axioms packed_encoded_head
#print axioms packed_encoded_cell
#print axioms packed_encoded_pair
#print axioms packed_cell_unchanged
#print axioms literal_next_work_actual
#print axioms literal_live_bundle
#print axioms fixed_digits_2
#print axioms fixed_digits_5
#print axioms liveN_list
#print axioms packed_encoded_input
#print axioms live_bundle_actual
#print axioms literal_live_actual
#print axioms literal_step_actual
#print axioms wire_shape_step_actual
#print axioms oneHot_shape
#print axioms invariant_wire_shape
#print axioms bound_shape_rebase
#print axioms bound_step_rebase
#print axioms dynamic_body_local
#print axioms chain_indexed
#print axioms rank_prefix_pack
#print axioms packed_length_marker
#print axioms dynamic_body_packed_exact
#print axioms static_rebase
#print axioms bitsCodec_total
#print axioms pairCodec_total
#print axioms listCodec_total
#print axioms wireCodec_total
#print axioms packedCodec_total
#print axioms marked_word_packed
#print axioms valid_native_formula_exact

end PaperI.LiveProof
