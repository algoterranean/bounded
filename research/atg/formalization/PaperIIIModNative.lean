import PaperIIIModSyntax

namespace ATGPaperIIIModNative
open PaperI.Native
open ATGPaperIIITrace

def mq (m : Nat) := 24*m

def scanRow (m state i a b : Nat) : Row :=
  let phase := state%24
  let residue := state/24
  let next := (residue+(if phase=5 ∧ i=2 then 1 else 0))%m*24+(phase+1)%24
  if i=0 then ⟨state,[a,b,2,1,1,0]⟩
  else if i=3 then ⟨mq m,[a,b,1,1,1,0]⟩
  else ⟨next,[a,b,2,1,1,0]⟩

def modRows (m : Nat) : List Row :=
  (List.range (mq m*36)).map fun j=>
    scanRow m (j/36) (j/9%4) (j/3%3) (j%3)
def modCode (m : Nat) : Code := ⟨mq m,modRows m⟩

theorem scanRow_legal (m state i a b : Nat) (hm : 0<m) (hs : state<mq m)
    (ha : a<3) (hb : b<3) : rowOK .search (mq m) (scanRow m state i a b)=true := by
  apply (rowOK_iff .search (mq m) _).mpr
  unfold scanRow
  have hd : (state/24+(if state%24=5 ∧ i=2 then 1 else 0))%m<m := Nat.mod_lt _ hm
  have hp : (state%24+1)%24<24 := Nat.mod_lt _ (by decide)
  split <;> try split
  all_goals simp [fields,ha,hb] <;> unfold mq at * <;> omega

theorem modRow_idx (m state i a b : Nat) (hs : state<mq m)
    (hi : i<4) (ha : a<3) (hb : b<3) :
    (modRows m).getD (36*state+9*i+3*a+b) (defaultRow (mq m))=scanRow m state i a b := by
  have h : 36*state+9*i+3*a+b<mq m*36 := by omega
  have h1 : (36*state+9*i+3*a+b)/36=state := by omega
  have h2 : (36*state+9*i+3*a+b)/9%4=i := by omega
  have h3 : (36*state+9*i+3*a+b)/3%3=a := by omega
  have h4 : (36*state+9*i+3*a+b)%3=b := by omega
  simp [modRows,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range h,h1,h2,h3,h4]

def rowWord (q : Nat) (r : Row) : List Bool :=
  beBits (width q) r.dest ++ r.actions.flatMap (beBits 2)

theorem fields_word_length (L : List Nat) : (L.flatMap (beBits 2)).length=2*L.length := by
  induction L with
  | nil => rfl
  | cons a as ih => simp [beBits_length,ih,Nat.mul_succ,Nat.add_comm]

theorem rowWord_length (q : Nat) (r : Row) (h : rowOK .search q r=true) :
    (rowWord q r).length=rowWidth .search q := by
  have hl := (rowOK_iff .search q r).mp h
  unfold rowWord rowWidth
  rw [List.length_append,beBits_length,fields_word_length,hl.2.1]

theorem encode_fields_roundtrip (L : List Nat) (j : Nat) (hj : j<L.length)
    (H : ∀ a∈L,a<3) :
    beValue (((L.flatMap (beBits 2)).drop (2*j)).take 2)=L[j] := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    have ha := H a List.mem_cons_self
    cases j with
    | zero =>
      simp only [Nat.mul_zero,List.flatMap_cons,List.drop_zero,List.getElem_cons_zero]
      have Ht := List.take_left (l₁:=beBits 2 a) (l₂:=as.flatMap (beBits 2))
      rw [beBits_length] at Ht
      rw [Ht]
      exact beBits_value 2 a (by omega)
    | succ j =>
      have hj' : j<as.length := by simpa using hj
      simp only [List.flatMap_cons,List.getElem_cons_succ,Nat.mul_succ,List.drop_append,beBits_length]
      have hl : (beBits 2 a).length≤2*j+2 := by rw [beBits_length]; omega
      rw [List.drop_of_length_le hl,List.nil_append,show 2*j+2-2=2*j by omega]
      exact ih j hj' (fun b hb=>H b (List.mem_cons_of_mem _ hb))

theorem row_decode (q : Nat) (r : Row) (h : rowOK .search q r=true) :
    ⟨beValue ((rowWord q r).take (width q)),
      (List.range (fields .search)).map fun j=>beValue (((rowWord q r).drop (width q+2*j)).take 2)⟩=r := by
  obtain ⟨hd,hl,ha⟩ := (rowOK_iff .search q r).mp h
  have h1 : beValue ((rowWord q r).take (width q))=r.dest := by
    unfold rowWord
    have Ht := List.take_left (l₁:=beBits (width q) r.dest) (l₂:=r.actions.flatMap (beBits 2))
    rw [beBits_length] at Ht
    rw [Ht]
    exact beBits_value _ _ (by have := width_bound q; omega)
  rw [h1]
  have h2 : (List.range (fields .search)).map (fun j=>beValue (((rowWord q r).drop (width q+2*j)).take 2))=r.actions := by
    apply List.ext_getElem
    · simp [hl]
    · intro j hj hj'
      simp only [List.getElem_map,List.getElem_range,rowWord,List.drop_append,beBits_length]
      have hh : (beBits (width q) r.dest).length≤width q+2*j := by rw [beBits_length]; omega
      rw [List.drop_of_length_le hh,List.nil_append,show width q+2*j-width q=2*j by omega]
      exact encode_fields_roundtrip _ _ hj' ha
  rw [h2]

theorem body_length (q : Nat) (L : List Row) (H : ∀ r∈L,rowOK .search q r=true) :
    (L.flatMap (rowWord q)).length=L.length*rowWidth .search q := by
  induction L with
  | nil => simp
  | cons r rs ih =>
    have hr := H r List.mem_cons_self
    have hrs : ∀ s∈rs,rowOK .search q s=true := fun s hs=>H s (List.mem_cons_of_mem _ hs)
    simp [List.flatMap_cons,rowWord_length _ _ hr,ih hrs,Nat.add_mul,Nat.add_comm]

theorem table_slice (q : Nat) (L : List Row) (H : ∀ r∈L,rowOK .search q r=true)
    (j : Nat) (hj : j<L.length) :
    ((L.flatMap (rowWord q)).drop (j*rowWidth .search q)).take (rowWidth .search q)=rowWord q L[j] := by
  induction L generalizing j with
  | nil => simp at hj
  | cons a as ih =>
    have ha := H a List.mem_cons_self
    cases j with
    | zero =>
      simp only [Nat.zero_mul,List.flatMap_cons,List.drop_zero,List.getElem_cons_zero]
      have Ht := List.take_left (l₁:=rowWord q a) (l₂:=as.flatMap (rowWord q))
      rw [rowWord_length _ _ ha] at Ht
      exact Ht
    | succ j =>
      have hj' : j<as.length := by simpa using hj
      simp only [List.flatMap_cons,List.getElem_cons_succ,Nat.succ_mul,List.drop_append,rowWord_length _ _ ha]
      have hle : (rowWord q a).length≤j*rowWidth .search q+rowWidth .search q := by
        rw [rowWord_length _ _ ha]; omega
      rw [List.drop_of_length_le hle,List.nil_append,show j*rowWidth .search q+rowWidth .search q-rowWidth .search q=j*rowWidth .search q by omega]
      exact ih (fun r hr=>H r (List.mem_cons_of_mem _ hr)) j hj'

theorem bodyRows_exact (q : Nat) (L : List Row) (H : ∀ r∈L,rowOK .search q r=true)
    (hl : L.length=q*scans .search) :
    bodyRows .search q (L.flatMap (rowWord q))=L := by
  apply List.ext_getElem
  · simp [bodyRows,hl]
  · intro j hj hj'
    simp only [bodyRows,List.getElem_map,List.getElem_range,rowFrom]
    rw [table_slice q L H j hj']
    exact row_decode q L[j] (H _ (List.getElem_mem hj'))

def markedCode (m : Nat) : List Bool :=
  mark (List.replicate (mq m) true++false::(modRows m).flatMap (rowWord (mq m)))

theorem modRows_legal (m : Nat) (hm : 0<m) : ∀ r∈modRows m,rowOK .search (mq m) r=true := by
  intro r hr
  obtain ⟨j,hj,he⟩ := List.mem_map.mp hr
  have hj' := List.mem_range.mp hj
  rw [← he]
  exact scanRow_legal _ _ _ _ _ hm (by omega) (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide))

theorem modRows_length (m : Nat) : (modRows m).length=mq m*scans .search := by
  simp [modRows,search_scans]

theorem modCode_valid (m : Nat) (hm : 0<m) :
    parseMarked .search (markedCode m)=some (modCode m) := by
  unfold markedCode parseMarked
  rw [unmark_mark]
  apply parseRaw_exact.mpr
  refine ⟨(modRows m).flatMap (rowWord (mq m)),rfl,?_,?_,?_,?_⟩
  · change 0<mq m; unfold mq; omega
  · change ((modRows m).flatMap (rowWord (mq m))).length=mq m*scans .search*rowWidth .search (mq m)
    rw [body_length _ _ (modRows_legal m hm),modRows_length]
  · exact (bodyRows_exact _ _ (modRows_legal m hm) (modRows_length m)).symm
  · exact modRows_legal m hm

def host (X : List Bool) (x : Nat) : List Bool :=
  (List.range (24*x)).map fun t=>blockBit (X.getD (t/24) false) (t%24)

theorem host_length (X : List Bool) (x : Nat) : (host X x).length=24*x := by simp [host]

theorem host_bit (X : List Bool) (x t : Nat) (ht : t<24*x) :
    (host X x).getD t false=blockBit (X.getD (t/24) false) (t%24) := by
  simp [host,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range ht]

def blankRow (T state hd : Nat) : Config :=
  ⟨state,hd,[0,0],[List.replicate (T+1) 0,List.replicate (T+1) 0],[]⟩

def physicalRow (T t residue : Nat) : Config :=
  blankRow T (24*residue+t%24) (t+1)

theorem blank_scan (T state hd : Nat) : scannedWork .search (blankRow T state hd)=[0,0] := by
  change [(List.replicate (T+1) 0).getD 0 0,(List.replicate (T+1) 0).getD 0 0]=_
  rfl

theorem zero_tape_set (T : Nat) :
    (List.replicate (T+1) (0:Nat)).set 0 0=List.replicate (T+1) 0 := by rw [List.replicate_succ]; rfl

theorem blank_apply (F : List Bool) (T state hd dest mi : Nat) :
    applyRow .search F (blankRow T state hd) ⟨dest,[0,0,mi,1,1,0]⟩=
      blankRow T dest (moveInput F.length hd mi) := by
  change Config.mk dest (moveInput F.length hd mi) [moveHead 0 1,moveHead 0 1]
    [(List.replicate (T+1) 0).set 0 0,(List.replicate (T+1) 0).set 0 0]
    ([]++appendAction .search 0)=_
  rw [zero_tape_set]
  rfl

theorem mod_initial (m T : Nat) (hm : 0<m) :
    initial .search (some (modCode m)) T=blankRow T 0 0 := by
  have hi := legal_initial_live (T:=T) (modCode_valid m hm)
  have hh := origin_initial .search (some (modCode m)) T
  cases he : initial .search (some (modCode m)) T with
  | mk s hd hs ws out =>
    rw [he] at hi hh
    obtain ⟨h1,h2,h3,h4⟩ := hh
    dsimp only at hi h1 h2 h3 h4
    subst s; subst hd; subst hs; subst ws; subst out; rfl

theorem actual_blank_rule (m T state hd : Nat) (F : List Bool) (hs : state<mq m) :
    actualRule .search (modCode m) F (blankRow T state hd)=scanRow m state (inputSymbol F hd) 0 0 := by
  unfold actualRule
  rw [blank_scan]
  have h := inputSymbol_bound F hd
  change (modRows m).getD (rowIndex .search state (inputSymbol F hd) [0,0]) _=_
  have hidx : rowIndex .search state (inputSymbol F hd) [0,0]=36*state+9*inputSymbol F hd+3*0+0 := by
    unfold rowIndex scanCode; rw [search_scans]; simp; omega
  rw [hidx]
  exact modRow_idx m state (inputSymbol F hd) 0 0 hs h (by decide) (by decide)

theorem mod_first (m T : Nat) (F : List Bool) (hm : 0<m) :
    step .search (some (modCode m)) F (initial .search (some (modCode m)) T)=physicalRow T 0 0 := by
  rw [mod_initial m T hm]
  have h : (blankRow T 0 0).state<(modCode m).q := by change 0<mq m; unfold mq; omega
  simp only [step,h,if_true]
  rw [actual_blank_rule m T 0 0 F h]
  change applyRow .search F (blankRow T 0 0) ⟨0,[0,0,2,1,1,0]⟩=_
  rw [blank_apply]
  simp [physicalRow,blankRow,moveInput,moveHead]

def sensor (X : List Bool) (t : Nat) : Bool :=
  if t%24=5 then X.getD (t/24) false else false

theorem mod_step_actual (m T : Nat) (X : List Bool) (x t residue : Nat)
    (_hm : 0<m) (hr : residue<m) (ht : t<24*x) :
    step .search (some (modCode m)) (host X x) (physicalRow T t residue)=
      physicalRow T (t+1) ((residue+ATGPaperIIITrace.bitNat (sensor X t))%m) := by
  have h : (physicalRow T t residue).state<(modCode m).q := by
    change 24*residue+t%24<24*m
    have hp : t%24<24 := Nat.mod_lt _ (by decide)
    omega
  have hhd : t+1≤(host X x).length := by rw [host_length]; omega
  have hread : inputSymbol (host X x) (t+1)=ATGPaperIIITrace.bitNat ((host X x).getD t false)+1 := by
    unfold inputSymbol
    rw [if_neg (by omega),if_pos hhd]
    rw [show t+1-1=t by omega]
    cases (host X x).getD t false <;> rfl
  simp only [step,h,if_true]
  unfold physicalRow at *
  rw [actual_blank_rule m T (24*residue+t%24) (t+1) (host X x) h,hread,host_bit X x t ht]
  have hd : (24*residue+t%24)/24=residue := by omega
  have hp : (24*residue+t%24)%24=t%24 := by omega
  have hphase : (t%24+1)%24=(t+1)%24 := by omega
  unfold scanRow
  rw [hd,hp]
  dsimp only
  rw [hphase]
  have hb : ATGPaperIIITrace.bitNat (blockBit (X.getD (t/24) false) (t%24))+1≠0 := by omega
  have hb' : ATGPaperIIITrace.bitNat (blockBit (X.getD (t/24) false) (t%24))+1≠3 := by
    have := bitNat_le (blockBit (X.getD (t/24) false) (t%24)); omega
  rw [if_neg hb,if_neg hb',blank_apply]
  have hin : moveInput (host X x).length (t+1) 2=t+2 := by
    unfold moveInput moveHead; rw [host_length]; omega
  rw [hin]
  have he : (if t%24=5 ∧ ATGPaperIIITrace.bitNat (blockBit (X.getD (t/24) false) (t%24))+1=2 then 1 else 0)
      =ATGPaperIIITrace.bitNat (sensor X t) := by
    by_cases hh : t%24=5
    · rw [hh,blockBit_sixth]
      simp [sensor,hh]
      cases X[t/24]?.getD false <;> rfl
    · simp [sensor,hh,ATGPaperIIITrace.bitNat]
  rw [he]
  congr 1 <;> omega

theorem chain_nth (f : Config→Config) (Z : List Config) (d : Config) (i : Nat)
    (hi : i+1<Z.length) (hc : Chain f Z) :
    Z.getD (i+1) d=f (Z.getD i d) := by
  induction Z generalizing i with
  | nil => simp at hi
  | cons a tail ih =>
    cases tail with
    | nil => simp at hi
    | cons b bs =>
      cases i with
      | zero => exact hc.1
      | succ i =>
        exact ih i (by simp at hi ⊢; omega) hc.2

theorem raw_sensor_eq (X : List Bool) (r t : Nat) (ht : t<24*r) :
    sensor X t=sensorBit (ATGPaperIIIModSyntax.inputBits X r) ⟨t,ht⟩ := by
  rw [sensorBit_eq]
  rfl

theorem raw_of_checked_rows (m : Nat) (hm : 0<m) (X : List Bool) (x r : Nat) (hr : r≤x)
    (cs : List Config)
    (hc : checkRows .search (some (modCode m)) (host X x) (1+24*r) cs=true) :
    ∃ P : RawPrefix m r (ATGPaperIIIModSyntax.inputBits X r),
      ∀ t : Fin (24*r+1), (cs.getD (t.val+1) (initial .search (some (modCode m)) (1+24*r))).state=
        24*(P.row t).val+t.val%24 := by
  let T := 1+24*r
  let d := initial .search (some (modCode m)) T
  obtain ⟨hl,h0,hchain⟩ := (checkRows_exact _ _ _ _ _).mp hc
  have hh0 : cs.getD 0 d=d := by
    obtain ⟨tail,he⟩ := List.head?_eq_some_iff.mp h0
    rw [he]; rfl
  have hi : ∀ t≤24*r, ∃ a<m,cs.getD (t+1) d=physicalRow T t a := by
    intro t
    induction t with
    | zero =>
      intro _
      refine ⟨0,hm,?_⟩
      rw [chain_nth _ _ _ 0 (by omega) hchain,hh0]
      exact mod_first _ _ _ hm
    | succ t ih =>
      intro ht
      obtain ⟨a,ha,hprev⟩ := ih (by omega)
      refine ⟨(a+ATGPaperIIITrace.bitNat (sensor X t))%m,Nat.mod_lt _ hm,?_⟩
      rw [chain_nth _ _ _ (t+1) (by omega) hchain,hprev]
      exact mod_step_actual _ _ _ _ _ _ hm ha (by omega)
  let v : Fin (24*r+1)→Nat := fun t => (cs.getD (t.val+1) d).state/24
  have hV : ∀ t : Fin (24*r+1), v t<m ∧ cs.getD (t.val+1) d=physicalRow T t.val (v t) := by
    intro t
    obtain ⟨a,ha,he⟩ := hi t.val (by omega)
    have hev : v t=a := by
      unfold v
      rw [he]
      change (24*a+t.val%24)/24=a
      omega
    exact ⟨hev ▸ ha,hev ▸ he⟩
  let P : RawPrefix m r (ATGPaperIIIModSyntax.inputBits X r) :=
    {row := fun t=>⟨v t,(hV t).1⟩
     init := by
       change v ⟨0,by omega⟩=0
       have h := (hV ⟨0,by omega⟩).2
       have hf : cs.getD 1 d=physicalRow T 0 0 := by
         rw [chain_nth _ _ _ 0 (by omega) hchain,hh0]
         exact mod_first _ _ _ hm
       rw [hf] at h
       have hstate := congrArg Config.state h
       change 24*0+0%24=24*v ⟨0,_⟩+0%24 at hstate
       omega
     update := by
       intro t
       have he := chain_nth _ _ d (t.val+1) (by omega) hchain
       have hp := (hV t.castSucc).2
       have hn := (hV t.succ).2
       change cs.getD (t.val+1) d=physicalRow T t.val (v t.castSucc) at hp
       change cs.getD (t.val+1+1) d=physicalRow T (t.val+1) (v t.succ) at hn
       rw [hp,hn] at he
       rw [mod_step_actual _ _ _ _ _ _ hm (hV t.castSucc).1 (by omega)] at he
       have hstate := congrArg Config.state he
       change 24*v t.succ+(t.val+1)%24=24*((v t.castSucc+ATGPaperIIITrace.bitNat (sensor X t.val))%m)+(t.val+1)%24 at hstate
       change v t.succ=(v t.castSucc+ATGPaperIIITrace.bitNat (sensorBit (ATGPaperIIIModSyntax.inputBits X r) t))%m
       rw [← raw_sensor_eq X r t.val t.isLt]
       omega }
  refine ⟨P,?_⟩
  intro t
  have h := congrArg Config.state (hV t).2
  exact h

theorem packed_scan_extract (m : Nat) (hm : 0<m) (X : List Bool) (x r : Nat) (hr : r≤x)
    (w : List Bool) (hw : checkPackedTrace .search (markedCode m) (mark (host X x)) (1+24*r) w=true) :
    ∃ R Z cs P,
      w=packTrace .search (mq m) (host X x).length (1+24*r) R Z ∧
      decodeList (decodeWire .search (mq m) (host X x).length (1+24*r)) Z=some cs ∧
      ∀ t : Fin (24*r+1), (cs.getD (t.val+1) (initial .search (some (modCode m)) (1+24*r))).state=
        24*((P : RawPrefix m r (ATGPaperIIIModSyntax.inputBits X r)).row t).val+t.val%24 := by
  have hmachine := traceMachine_valid (modCode_valid m hm)
  obtain ⟨R,Z,hg,he,hwire⟩ := (checkPacked_exact (unmark_mark (host X x))).mp hw
  rw [hmachine] at he
  obtain ⟨hrank,cs,hd,hc⟩ := (wireTrace_exact (unmark_mark (host X x))).mp hwire
  rw [hmachine] at hd hc
  obtain ⟨P,hP⟩ := raw_of_checked_rows m hm X x r hr cs ((checkRows_exact _ _ _ _ _).mpr hc)
  exact ⟨R,Z,cs,P,he,hd,hP⟩

theorem makeChain_from_rows (f : Config→Config) (N : Nat) (R : Nat→Config)
    (H : ∀ i<N,R (i+1)=f (R i)) :
    makeChain f (R 0) N=(List.range (N+1)).map R := by
  induction N generalizing R with
  | zero => rfl
  | succ N ih =>
    have hshift : ∀ i<N,R (i+1+1)=f (R (i+1)) := fun i hi=>H (i+1) (by omega)
    have E := ih (fun i=>R (i+1)) hshift
    rw [makeChain,List.range_succ_eq_map,List.map_cons,List.map_map]
    rw [← H 0 (by omega)]
    congr 1

def rowsFromRaw {m r : Nat} {X : List Bool}
    (P : RawPrefix m r (ATGPaperIIIModSyntax.inputBits X r)) (t : Nat) : Config :=
  if t=0 then initial .search (some (modCode m)) (1+24*r)
  else physicalRow (1+24*r) (t-1) (rawAt P (t-1))

theorem rowsFromRaw_checked {m r : Nat} {X : List Bool}
    (P : RawPrefix m r (ATGPaperIIIModSyntax.inputBits X r)) (hm : 0<m) (x : Nat) (hr : r≤x) :
    checkRows .search (some (modCode m)) (host X x) (1+24*r)
      ((List.range (1+24*r+1)).map (rowsFromRaw P))=true := by
  have H : ∀ t<1+24*r,rowsFromRaw P (t+1)=step .search (some (modCode m)) (host X x) (rowsFromRaw P t) := by
    intro t ht
    cases t with
    | zero =>
      simp only [rowsFromRaw,show 0+1≠0 by decide,if_false,if_true,Nat.add_sub_cancel]
      rw [mod_first _ _ _ hm,rawAt_eq P 0 (by omega),P.init]
    | succ t =>
      have htr : t<24*r := by omega
      have htx : t<24*x := by omega
      have hrow : rawAt P t<m := rawAt_bound P _ (by omega)
      simp only [rowsFromRaw,Nat.succ_ne_zero,Nat.add_one,if_false,Nat.succ_sub_one]
      rw [mod_step_actual _ _ _ _ _ _ hm hrow htx,rawAt_step P t htr,raw_sensor_eq X r t htr]
  rw [← makeChain_from_rows _ _ _ H]
  have hi : rowsFromRaw P 0=initial .search (some (modCode m)) (1+24*r) := rfl
  rw [hi]
  exact (checkRows_exact _ _ _ _ _).mpr ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩

/-- Explicit packed witness whose rows are comprehended from the supplied
    residue table, not newly evaluated by makeChain. -/
def packedFromRaw {m r : Nat} {X : List Bool}
    (P : RawPrefix m r (ATGPaperIIIModSyntax.inputBits X r)) (x : Nat) : List Bool :=
  packTrace .search (mq m) (host X x).length (1+24*r) (rankRows (mq m))
    (((List.range (1+24*r+1)).map (rowsFromRaw P)).map
      (encodeWire .search (mq m) (host X x).length (1+24*r)))

theorem packedFromRaw_checked {m r : Nat} {X : List Bool}
    (P : RawPrefix m r (ATGPaperIIIModSyntax.inputBits X r)) (hm : 0<m) (x : Nat) (hr : r≤x) :
    checkPackedTrace .search (markedCode m) (mark (host X x)) (1+24*r) (packedFromRaw P x)=true :=
  @checked_packed_roundtrip_valid .search (markedCode m) (host X x) (modCode m) (1+24*r) ((List.range (1+24*r+1)).map (rowsFromRaw P)) (modCode_valid m hm) (rowsFromRaw_checked P hm x hr)

/-- A literal bounded old-language modular-prefix witness gives an actual
    native packed trace, and a supplied actual packed trace yields a literal
    bounded old-language modular-prefix witness. Same r,x throughout. -/
theorem literal_to_packed (m : Nat) (hm : 0<m) (X : List Bool) (x r : Nat) (hr : r≤x) (Z : List Bool)
    (h : ATG.TwoSorted.Eval PaperI.NativeFormula.listModel (fun _=>r)
      (fun i=>if i=0 then X else Z) (ATGPaperIIIModSyntax.modFormula m)) :
    ∃ w,checkPackedTrace .search (markedCode m) (mark (host X x)) (1+24*r) w=true := by
  obtain ⟨P⟩ := ATGPaperIIIModSyntax.modFormula_prefix hm h
  exact ⟨packedFromRaw (rawFromPrefix P) x,packedFromRaw_checked _ hm x hr⟩

theorem packed_to_literal (m : Nat) (hm : 0<m) (X : List Bool) (x r : Nat) (hr : r≤x) (w : List Bool)
    (hw : checkPackedTrace .search (markedCode m) (mark (host X x)) (1+24*r) w=true) :
    ∃ Z,ATG.TwoSorted.Eval PaperI.NativeFormula.listModel (fun _=>r)
      (fun i=>if i=0 then X else Z) (ATGPaperIIIModSyntax.modFormula m) := by
  obtain ⟨R,Z,cs,P,he,hd,hP⟩ := packed_scan_extract m hm X x r hr w hw
  let Q := prefixFromRaw P
  exact ⟨ATGPaperIIIModSyntax.rowWord Q,ATGPaperIIIModSyntax.prefix_formula hm Q⟩

end ATGPaperIIIModNative
#print axioms ATGPaperIIIModNative.scanRow_legal
#print axioms ATGPaperIIIModNative.modRow_idx
#print axioms ATGPaperIIIModNative.fields_word_length
#print axioms ATGPaperIIIModNative.rowWord_length
#print axioms ATGPaperIIIModNative.encode_fields_roundtrip
#print axioms ATGPaperIIIModNative.row_decode
#print axioms ATGPaperIIIModNative.body_length
#print axioms ATGPaperIIIModNative.table_slice
#print axioms ATGPaperIIIModNative.bodyRows_exact
#print axioms ATGPaperIIIModNative.modRows_legal
#print axioms ATGPaperIIIModNative.modRows_length
#print axioms ATGPaperIIIModNative.modCode_valid
#print axioms ATGPaperIIIModNative.host_length
#print axioms ATGPaperIIIModNative.host_bit
#print axioms ATGPaperIIIModNative.blank_scan
#print axioms ATGPaperIIIModNative.zero_tape_set
#print axioms ATGPaperIIIModNative.blank_apply
#print axioms ATGPaperIIIModNative.mod_initial
#print axioms ATGPaperIIIModNative.actual_blank_rule
#print axioms ATGPaperIIIModNative.mod_first
#print axioms ATGPaperIIIModNative.mod_step_actual
#print axioms ATGPaperIIIModNative.chain_nth
#print axioms ATGPaperIIIModNative.raw_sensor_eq
#print axioms ATGPaperIIIModNative.raw_of_checked_rows
#print axioms ATGPaperIIIModNative.packed_scan_extract
#print axioms ATGPaperIIIModNative.makeChain_from_rows
#print axioms ATGPaperIIIModNative.rowsFromRaw_checked
#print axioms ATGPaperIIIModNative.packedFromRaw_checked
#print axioms ATGPaperIIIModNative.literal_to_packed
#print axioms ATGPaperIIIModNative.packed_to_literal
