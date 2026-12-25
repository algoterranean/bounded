import PaperIIIV0MoreArith
import PaperIIIModNative

namespace ATGPaperIIINativeScanFormula
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIModSyntax

def q (m : Nat) := 24*m
def rankRaw (m : Nat) : List Bool :=
  (PaperI.Native.listCodec (PaperI.Native.bitsCodec (PaperI.Native.width (q m))) (q m+2)).encode
    (PaperI.Native.rankRows (q m))
def rankSize (m : Nat) := (q m+2)*PaperI.Native.width (q m)

theorem rankRaw_length (m : Nat) : (rankRaw m).length=rankSize m := by
  unfold rankRaw rankSize
  rw [(PaperI.Native.listCodec _ _).encode_size _ (PaperI.Native.rankRows_packable (q m)),
    PaperI.Native.listCodec_size]
  rfl

def trueIndices (w : List Bool) : List Nat :=
  (List.range w.length).filter fun j=>w.getD j false

def fixedOne : List Nat→E→P
  | [],_=>fun _=>.falsum
  | j::js,k=>or (eq k (numeral j)) (fixedOne js k)

theorem fixedOne_eval (L : List Nat) (k : E) (d : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (fixedOne L k d) ↔ (show Nat from evalTerm listModel n s (k d))∈L := by
  induction L with
  | nil=>simp [fixedOne,Eval]
  | cons j js ih=>
    simp only [fixedOne,PaperI.NativeFormula.or,eq,numeral,Eval,eval_natTerm,ih,List.mem_cons]

def timeBound (r : E) : E := add one (mul (numeral 24) r)
def inputWidth (x : E) : E := add (mul (numeral 24) x) (numeral 2)
def fieldsBase (m : Nat) (x : E) : E := add (numeral (q m+2)) (inputWidth x)
def stride (m : Nat) (x r : E) : E :=
  add (fieldsBase m x) (mul (numeral 8) (succ (timeBound r)))
def total (m : Nat) (x r : E) : E :=
  add (numeral (rankSize m)) (mul (succ (timeBound r)) (stride m x r))

def stateFlag (m : Nat) (t c r : E) : P :=
  or (and (eq t zero) (eq c zero))
    (existsN r fun j=>existsN (numeral 23) fun k=>existsN (numeral m) fun a=>
      and (lt a (numeral m))
        (and (or (lt j r) (eq k zero))
          (and (eq t (add (add one (mul (numeral 24) j)) k))
            (and (eq c (add (mul (numeral 24) a) k))
              (or (and (lt k (numeral 6)) (bit (addr m j a) 0))
                  (and (le (numeral 6) k) (bit (addr m (succ j) a) 0)))))))

def rowFlag (m : Nat) (t c x r : E) : P :=
  or (stateFlag m t c r)
    (or (eq c (add (numeral (q m+2)) t))
      (or (eq c (fieldsBase m x))
        (or (eq c (add (fieldsBase m x) (succ (timeBound r))))
          (eq c (add (fieldsBase m x) (mul (numeral 6) (succ (timeBound r))))))))

def nativeBit (m : Nat) (j r x : E) : P :=
  or (eq j (total m x r))
    (or (fixedOne (trueIndices (rankRaw m)) j)
      (existsN (timeBound r) fun t=>
        existsN (stride m x r) fun c=>and (lt c (stride m x r))
          (and (eq j (add (numeral (rankSize m)) (add (mul t (stride m x r)) c)))
            (rowFlag m t c x r))))

/-- Free numbers r=0,x=1, strings Z=0 (supplied residue table),
    Y=1 (literal native single-word packed trace). -/
def nativeSpec (m : Nat) : Formula :=
  let r := free 0
  let x := free 1
  let A := total m x r
  (and (le (len 1) (succ A))
    (all (succ A) fun j=>imp (lt j (succ A)) (iff (bit j 1) (nativeBit m j r x)))) 0

/-- The literal data bit predicate used by comprehension. It explicitly
    includes static rank bits, every physical state coordinate, input head,
    both initial work heads, all blank work cells, zero output length and
    zero output bits, and the final marker. -/
theorem nativeSpec_build (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat)
    (n : NEnv M) (Z : M.Str) :
    ∃ Y,Eval M n (fun i=>if i=0 then Z else Y) (nativeSpec m) := by
  let s : SEnv M := fun _=>Z
  let b := evalTerm M n s ((succ (total m (free 1) (free 0))) 0)
  obtain ⟨Y,hY,he⟩ := comprehension_of_satisfies M HV ((nativeBit m (free 0) (free 1) (free 2)) 0) n s b
  refine ⟨Y,?_⟩
  -- The formula is large but capture-free; all reads are from Z only.
  simp only [nativeSpec,nativeBit,rowFlag,stateFlag,total,stride,fieldsBase,inputWidth,timeBound,
    all,existsN,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    imp,iff,add,mul,zero,one,succ,numeral,addr,Eval,evalTerm,push,s,
    b,evalNatTerm_generic] at he hY ⊢
  refine ⟨hY,?_⟩
  intro j _ hj
  -- Fixed rank test contains no string occurrences; its argument is j.
  have hRank : Eval M (push j n) (fun _=>Z) (fixedOne (trueIndices (rankRaw m)) (free 0) 0) ↔
    Eval M (push j n) (fun i=>if i=0 then Z else Y) (fixedOne (trueIndices (rankRaw m)) (fun e=>.var (e-1)) 1) := by
    induction (trueIndices (rankRaw m)) with
    | nil=>rfl
    | cons k ks ih=>
      simp only [fixedOne,PaperI.NativeFormula.or,eq,numeral,Eval,evalTerm,push,free,evalNatTerm_generic]
      exact or_congr Iff.rfl ih
  have hh := he j hj
  rw [hRank] at hh
  exact ⟨hh.mp,hh.mpr⟩

def T (r : Nat) := 1+24*r
def N (x : Nat) := 24*x
def base (m x : Nat) := q m+2+(N x+2)
def strideN (m x r : Nat) := base m x+8*(T r+1)
def totalN (m x r : Nat) := rankSize m+(T r+1)*strideN m x r

def StateFlagN (m r : Nat) (Z : List Bool) (t c : Nat) : Prop :=
  (t=0 ∧ c=0) ∨ ∃ j≤r,∃ k≤23,∃ a<m,
    (j<r ∨ k=0) ∧ t=1+24*j+k ∧ c=24*a+k ∧
      ((k<6 ∧ bitAt Z (j*m+a)) ∨ (6≤k ∧ bitAt Z ((j+1)*m+a)))

def RowFlagN (m x r : Nat) (Z : List Bool) (t c : Nat) : Prop :=
  StateFlagN m r Z t c ∨ c=q m+2+t ∨ c=base m x ∨
    c=base m x+(T r+1) ∨ c=base m x+6*(T r+1)

def NativeLocal (m x r : Nat) (Z Y : List Bool) : Prop :=
  Y.length≤totalN m x r+1 ∧ ∀ j<totalN m x r+1,
    bitAt Y j ↔ j=totalN m x r ∨ j∈trueIndices (rankRaw m) ∨
      ∃ t≤T r,∃ c<strideN m x r,j=rankSize m+(t*strideN m x r+c) ∧ RowFlagN m x r Z t c

theorem fixedOne_eval_model (L : List Nat) (k : E) (d : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (fixedOne L k d) ↔ (show Nat from evalTerm listModel n s (k d))∈L :=
  fixedOne_eval L k d n s

theorem nativeSpec_eval (m : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (nativeSpec m) ↔ NativeLocal m (n 1) (n 0) (s 0) (s 1) := by
  simp [nativeSpec,nativeBit,rowFlag,stateFlag,total,stride,fieldsBase,inputWidth,timeBound,
    NativeLocal,RowFlagN,StateFlagN,totalN,strideN,base,T,N,bitAt,listModel,
    all,existsN,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    imp,iff,add,mul,zero,one,succ,numeral,addr,Eval,evalTerm,push,eval_natTerm_expanded,
    Nat.lt_iff_le_and_ne,and_imp,Nat.mul_comm 24, and_assoc]
  -- Explicit rank formula lemma, then local equivalence of quantifier bounds.
  -- normalize standard expressions after interpreting the literal formula.
  intro _
  constructor
  · intro H j hj hn
    have hh := H j hj hn
    have e : Eval listModel (push j n) s (fixedOne (trueIndices (rankRaw m)) (fun e=>.var (e-1)) 1) ↔ j∈trueIndices (rankRaw m) :=
      fixedOne_eval _ _ _ _ _
    unfold listModel at e
    rw [e] at hh
    exact ⟨hh.1,hh.2⟩
  · intro H j hj hn
    have hh := H j hj hn
    have e : Eval listModel (push j n) s (fixedOne (trueIndices (rankRaw m)) (fun e=>.var (e-1)) 1) ↔ j∈trueIndices (rankRaw m) :=
      fixedOne_eval _ _ _ _ _
    unfold listModel at e
    rw [e]
    exact ⟨hh.mp,hh.mpr⟩

def stateN {m r : Nat} {X : List Bool}
    (P : ATGPaperIIITrace.Prefix m r (inputBits X r)) (t : Nat) : Nat :=
  if t=0 then 0 else 24*ATGPaperIIITrace.rawAt (ATGPaperIIITrace.rawFromPrefix P) (t-1)+(t-1)%24

theorem stateFlag_exact {m r : Nat} {X Z : List Bool}
    (P : ATGPaperIIITrace.Prefix m r (inputBits X r))
    (hP : ∀ j : Fin (r+1),∀ z<m,bitAt Z (j.val*m+z) ↔ (P.row j).val=z)
    (t c : Nat) (ht : t≤T r) : StateFlagN m r Z t c ↔ c=stateN P t := by
  by_cases h0 : t=0
  · subst t
    unfold StateFlagN stateN
    rw [if_pos rfl]
    constructor
    · rintro (⟨_,hc⟩|⟨j,hj,k,hk,a,ha,hjk,ht,hc,hbit⟩)
      · exact hc
      · omega
    · intro hc; exact Or.inl ⟨rfl,hc⟩
  · let j := (t-1)/24
    let k := (t-1)%24
    have htk : t=1+24*j+k := by dsimp [j,k]; omega
    have hk : k≤23 := by dsimp [k]; omega
    have hj : j≤r := by unfold T at ht; omega
    have hjk : j<r ∨ k=0 := by unfold T at ht; omega
    have hraw : t-1<24*r+1 := by unfold T at ht; omega
    have hJ : j+(if 6≤k then 1 else 0)<r+1 := by split <;> omega
    let i : Fin (r+1) := ⟨j+(if 6≤k then 1 else 0),hJ⟩
    have hs : stateN P t=24*(P.row i).val+k := by
      unfold stateN
      rw [if_neg h0,ATGPaperIIITrace.rawAt_eq _ _ hraw]
      rfl
    have hA := (P.row i).isLt
    constructor
    · rintro (⟨ht0,_⟩|⟨j',hj',k',hk',a,ha',hjk',ht',hc,hbit⟩)
      · exact False.elim (h0 ht0)
      · have hje : j'=j := by omega
        have hke : k'=k := by omega
        subst j'; subst k'
        rw [hs,hc]
        have hres : (P.row i).val=a := by
          rcases hbit with ⟨hsmall,hb⟩|⟨hbig,hb⟩
          · have hi : i.val=j := by simp [i,show ¬6≤k by omega]
            have he := hP i a ha'
            rw [hi] at he
            exact he.mp hb
          · have hi : i.val=j+1 := by simp [i,hbig]
            have he := hP i a ha'
            rw [hi] at he
            exact he.mp hb
        rw [hres]
    · intro he
      refine Or.inr ⟨j,hj,k,hk,(P.row i).val,hA,hjk,htk,he.trans hs,?_⟩
      by_cases hb : k<6
      · left
        refine ⟨hb,?_⟩
        have hi : i.val=j := by simp [i,show ¬6≤k by omega]
        have he := hP i _ hA
        rw [hi] at he
        exact he.mpr rfl
      · right
        have hbig : 6≤k := by omega
        refine ⟨hbig,?_⟩
        have hi : i.val=j+1 := by simp [i,hbig]
        have he := hP i _ hA
        rw [hi] at he
        exact he.mpr rfl

theorem stateN_bound {m r : Nat} {X : List Bool}
    (P : ATGPaperIIITrace.Prefix m r (inputBits X r)) (hm : 0<m) (t : Nat) (ht : t≤T r) :
    stateN P t<q m+2 := by
  unfold stateN q
  split
  · omega
  · have hraw : t-1<24*r+1 := by unfold T at ht; omega
    have h := ATGPaperIIITrace.rawAt_bound (ATGPaperIIITrace.rawFromPrefix P) _ hraw
    omega

def blankWireBits (m x r st t : Nat) : List Bool :=
  PaperI.Native.oneHot (q m+2) st ++
  PaperI.Native.oneHot (N x+2) t ++
  PaperI.Native.oneHot (T r+1) 0 ++ PaperI.Native.oneHot (T r+1) 0 ++
  List.replicate (4*(T r+1)) false ++ PaperI.Native.oneHot (T r+1) 0 ++
  List.replicate (T r+1) false

theorem blankWire_length (m x r st t : Nat) :
    (blankWireBits m x r st t).length=strideN m x r := by
  simp [blankWireBits,strideN,base,PaperI.Native.oneHot_length]; omega

theorem blankWire_bit (m x r st t c : Nat) (hs : st<q m+2) (ht : t<N x+2) (_hc : c<strideN m x r) :
    bitAt (blankWireBits m x r st t) c ↔
      c=st ∨ c=q m+2+t ∨ c=base m x ∨ c=base m x+(T r+1) ∨ c=base m x+6*(T r+1) := by
  unfold bitAt blankWireBits
  simp [List.getD_eq_getElem?_getD,List.getElem?_append,PaperI.Native.oneHot,
    List.length_range,List.getElem?_replicate,Nat.add_assoc,base]
  -- use exact segment boundaries
  repeat' first | split
  all_goals simp_all <;> omega

open PaperI.Native
open ATGPaperIIIModNative

theorem replicate_cat (a b : Nat) (x : Bool) :
    List.replicate a x++List.replicate b x=List.replicate (a+b) x := by
  induction a with
  | zero=>simp
  | succ a ih=>rw [List.replicate_succ,List.cons_append,ih,Nat.succ_add,List.replicate_succ]

theorem encode_replicate_zero (T : Nat) :
    (listCodec (bitsCodec 2) T).encode ((List.replicate T 0).map (beBits 2))=
    List.replicate (2*T) false := by
  induction T with
  | zero=>rfl
  | succ t ih=>
    rw [List.replicate_succ,List.map_cons]
    change [false,false]++(listCodec (bitsCodec 2) t).encode ((List.replicate t 0).map (beBits 2))=_
    rw [ih]
    change List.replicate 2 false++List.replicate (2*t) false=_
    rw [replicate_cat,Nat.mul_succ,Nat.add_comm]

theorem encode_blank_wire (m x r st t : Nat) :
    (wireCodec .search (q m) (N x) (T r)).encode
      (encodeWire .search (q m) (N x) (T r) (blankRow (T r) st t))=
      blankWireBits m x r st t := by
  simp only [wireCodec,isoCodec,tupleCodec,wireTuple,pairCodec,encodeWire,blankRow,
    outWidth,tapes,List.map_cons,List.map_nil,List.length_nil,Nat.sub_zero,
    List.nil_append,listCodec,consCodec,nilCodec,bitsCodec]
  -- Two blank work tape blocks have exactly 2(T+1) zero bits each.
  have he := encode_replicate_zero (T r+1)
  change oneHot (q m+2) st ++ (oneHot (N x+2) t ++
    ((oneHot (T r+1) 0 ++ (oneHot (T r+1) 0 ++ [])) ++
    (((listCodec (bitsCodec 2) (T r+1)).encode ((List.replicate (T r+1) 0).map (beBits 2)) ++
      ((listCodec (bitsCodec 2) (T r+1)).encode ((List.replicate (T r+1) 0).map (beBits 2)) ++ [])) ++
    (oneHot (T r+1) 0 ++ List.replicate (T r+1) false)))) = _
  rw [he]
  simp only [blankWireBits,List.append_nil,List.append_assoc]
  rw [← List.append_assoc (List.replicate (2*(T r+1)) false),replicate_cat]
  have h : 2*(T r+1)+2*(T r+1)=4*(T r+1) := by omega
  rw [h]

theorem rowsFromRaw_blank {m r : Nat} {X : List Bool}
    (P : ATGPaperIIITrace.Prefix m r (inputBits X r)) (hm : 0<m) (t : Nat) :
    rowsFromRaw (ATGPaperIIITrace.rawFromPrefix P) t=blankRow (T r) (stateN P t) t := by
  unfold rowsFromRaw stateN
  by_cases ht : t=0
  · subst t
    simp [T,mod_initial _ _ hm]
  · rw [if_neg ht,if_neg ht]
    unfold physicalRow T
    congr 1
    omega

theorem list_range_codec {α : Type} (A : Codec α) (k : Nat) (f : Nat→α) :
    (listCodec A k).encode ((List.range k).map f)=(List.range k).flatMap (fun i=>A.encode (f i)) := by
  induction k generalizing f with
  | zero=>rfl
  | succ k ih =>
    rw [List.range_succ_eq_map,List.map_cons,List.map_map,List.flatMap_cons,List.flatMap_map]
    change A.encode (f 0) ++ (listCodec A k).encode ((List.range k).map (fun i=>f (i+1)))=_
    rw [ih]

theorem packed_flat {m r : Nat} {X : List Bool} (P : ATGPaperIIITrace.Prefix m r (inputBits X r))
    (hm : 0<m) (x : Nat) :
    packedFromRaw (ATGPaperIIITrace.rawFromPrefix P) x=
      mark (rankRaw m++(List.range (T r+1)).flatMap fun t=>blankWireBits m x r (stateN P t) t) := by
  unfold packedFromRaw packTrace packedCodec pairCodec rankRaw
  change mark ((listCodec (bitsCodec (PaperI.Native.width (q m))) (q m+2)).encode (rankRows (q m)) ++ _)=_
  congr 2
  rw [List.map_map,list_range_codec]
  apply congrArg (List.flatMap · _)
  funext t
  change (wireCodec .search (q m) (host X x).length (1+24*r)).encode
    (encodeWire .search (q m) (host X x).length (1+24*r) (rowsFromRaw (ATGPaperIIITrace.rawFromPrefix P) t))=_
  rw [rowsFromRaw_blank P hm,host_length]
  exact encode_blank_wire m x r (stateN P t) t

theorem flatMap_bit {α : Type} (L : List α) (f : α→List Bool) (w j : Nat) (d : α)
    (H : ∀ a∈L,(f a).length=w) :
    bitAt (L.flatMap f) j ↔
      ∃ i<L.length,∃ c<w,j=i*w+c ∧ bitAt (f (L.getD i d)) c := by
  induction L generalizing j with
  | nil => simp [bitAt]
  | cons a as ih =>
    have ha := H a List.mem_cons_self
    have ht : ∀ x∈as,(f x).length=w := fun x hx=>H x (List.mem_cons_of_mem _ hx)
    have he := ih (j-w) ht
    simp only [List.flatMap_cons,bitAt,List.getD_eq_getElem?_getD,List.getElem?_append,ha]
    by_cases hj : j<w
    · rw [if_pos hj]
      constructor
      · intro hb; exact ⟨0,by simp,j,hj,by omega,hb⟩
      · rintro ⟨i,hi,c,hc,he,hb⟩
        cases i with
        | zero =>
          have h : j=c := by omega
          subst c; exact hb
        | succ i =>
          rw [Nat.succ_mul] at he
          omega
    · rw [if_neg hj]
      constructor
      · intro hb
        obtain ⟨i,hi,c,hc,he',hb'⟩ := he.mp hb
        refine ⟨i+1,by simp; omega,c,hc,?_,?_⟩
        · rw [Nat.succ_mul]; omega
        · exact hb'
      · rintro ⟨i,hi,c,hc,he',hb⟩
        cases i with
        | zero =>
          have h : j=c := by omega
          omega
        | succ i =>
          apply he.mpr
          refine ⟨i,by simp at hi; omega,c,hc,?_,?_⟩
          · rw [Nat.succ_mul] at he'; omega
          · exact hb

theorem nativeRowBits_exact {m r : Nat} {X Z : List Bool}
    (P : ATGPaperIIITrace.Prefix m r (inputBits X r))
    (hP : ∀ j : Fin (r+1),∀ z<m,bitAt Z (j.val*m+z) ↔ (P.row j).val=z)
    (hm : 0<m) (x t c : Nat) (hr : r≤x) (ht : t≤T r) (hc : c<strideN m x r) :
    bitAt (blankWireBits m x r (stateN P t) t) c ↔ RowFlagN m x r Z t c := by
  rw [blankWire_bit m x r _ t c (stateN_bound P hm t ht)
    (by unfold T at ht; unfold N; omega) hc]
  unfold RowFlagN
  rw [stateFlag_exact P hP t c ht]

theorem rank_index (m j : Nat) : j∈trueIndices (rankRaw m) ↔ bitAt (rankRaw m) j := by
  unfold trueIndices bitAt
  simp only [List.mem_filter,List.mem_range]
  constructor
  · exact fun h=>h.2
  · intro h
    have hl : j<(rankRaw m).length := by
      by_cases he : j<(rankRaw m).length
      · exact he
      · have hfalse : (rankRaw m).getD j false=false := by
          rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]; rfl
        exact False.elim (Bool.false_ne_true (hfalse.symm.trans h))
    exact ⟨hl,h⟩

theorem packed_NativeLocal {m r : Nat} {X Z : List Bool}
    (P : ATGPaperIIITrace.Prefix m r (inputBits X r))
    (hP : ∀ j : Fin (r+1),∀ z<m,bitAt Z (j.val*m+z) ↔ (P.row j).val=z)
    (hm : 0<m) (x : Nat) (hr : r≤x) :
    NativeLocal m x r Z (packedFromRaw (ATGPaperIIITrace.rawFromPrefix P) x) := by
  rw [packed_flat P hm x]
  let f := fun t=>blankWireBits m x r (stateN P t) t
  let R := (List.range (T r+1)).flatMap f
  have hR : R.length=(T r+1)*strideN m x r := by
    have h : ∀ l : List Nat,(l.flatMap f).length=l.length*strideN m x r := by
      intro l; induction l with
      | nil=>simp
      | cons a l ih=>
        simp only [List.flatMap_cons,List.length_append,ih,List.length_cons,Nat.succ_mul]
        change (blankWireBits m x r (stateN P a) a).length+_= _
        rw [blankWire_length,Nat.add_comm]
    change ((List.range (T r+1)).flatMap f).length=_
    rw [h,List.length_range]
  have hA : (rankRaw m++R).length=totalN m x r := by
    rw [List.length_append,rankRaw_length,hR]; rfl
  change NativeLocal m x r Z (mark (rankRaw m++R))
  refine ⟨by unfold mark; rw [List.length_append,hA]; simp,?_⟩
  intro j hj
  by_cases he : j=totalN m x r
  · subst j
    have hmark : bitAt (mark (rankRaw m++R)) (totalN m x r) := by
      rw [← hA]; simp [bitAt,mark,List.getD_eq_getElem?_getD]
    simp [hmark]
  · have hj' : j<(rankRaw m++R).length := by omega
    unfold bitAt
    rw [mark_getD_data hj']
    change bitAt (rankRaw m++R) j ↔ _
    unfold bitAt
    rw [List.getD_eq_getElem?_getD,List.getElem?_append,rankRaw_length]
    by_cases hk : j<rankSize m
    · rw [if_pos hk]
      constructor
      · intro hb; exact Or.inr (Or.inl ((rank_index m j).mpr hb))
      · rintro (hh|hh|⟨t,ht,c,hc,he',hbit⟩)
        · exact False.elim (he hh)
        · exact (rank_index m j).mp hh
        · omega
    · rw [if_neg hk]
      have hf := flatMap_bit (List.range (T r+1)) f (strideN m x r) (j-rankSize m) 0
        (fun t _=>blankWire_length _ _ _ _ _)
      constructor
      · intro hb
        obtain ⟨t,ht,c,hc,he',hbit⟩ := hf.mp hb
        have ht' : t≤T r := by simp at ht; omega
        have heGet : (List.range (T r+1)).getD t 0=t := by
          simp [List.getD_eq_getElem?_getD,List.getElem?_range (show t<T r+1 by omega)]
        rw [heGet] at hbit
        exact Or.inr (Or.inr ⟨t,ht',c,hc,by omega,(nativeRowBits_exact P hP hm x t c hr ht' hc).mp hbit⟩)
      · rintro (hh|hh|⟨t,ht,c,hc,he',hbit⟩)
        · exact False.elim (he hh)
        · have hlt := (List.mem_filter.mp hh).1
          rw [List.mem_range,rankRaw_length] at hlt
          exact False.elim (hk hlt)
        · apply hf.mpr
          have heGet : (List.range (T r+1)).getD t 0=t := by
            simp [List.getD_eq_getElem?_getD,List.getElem?_range (show t<T r+1 by omega)]
          refine ⟨t,by simp;omega,c,hc,by omega,?_⟩
          rw [heGet]
          exact (nativeRowBits_exact P hP hm x t c hr ht hc).mpr hbit

theorem nativeLocal_length (m x r : Nat) (Z Y : List Bool) (h : NativeLocal m x r Z Y) :
    Y.length=totalN m x r+1 := by
  have hm := (h.2 _ (by omega)).mpr (Or.inl rfl)
  have hlt : totalN m x r<Y.length := by
    by_cases he : totalN m x r<Y.length
    · exact he
    · have hf : Y.getD (totalN m x r) false=false := by
        rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]; rfl
      exact False.elim (Bool.false_ne_true (hf.symm.trans hm))
  have hl := h.1
  omega

theorem nativeLocal_unique (m x r : Nat) (Z Y W : List Bool)
    (hY : NativeLocal m x r Z Y) (hW : NativeLocal m x r Z W) : Y=W := by
  have hy := nativeLocal_length m x r Z Y hY
  have hw := nativeLocal_length m x r Z W hW
  apply bits_eq_of_getD (hy.trans hw.symm)
  intro j hj
  apply Bool.eq_iff_iff.mpr
  change bitAt Y j↔bitAt W j
  exact (hY.2 j (by omega)).trans ((hW.2 j (by omega)).symm)

theorem nativeSpec_actual (m : Nat) (hm : 0<m) (X Z Y : List Bool) (x r : Nat) (hr : r≤x)
    (hZ : ModLocal m r X Z)
    (hY : Eval listModel (pairEnv r x) (fun i=>if i=0 then Z else Y) (nativeSpec m)) :
    checkPackedTrace .search (markedCode m) (mark (host X x)) (1+24*r) Y=true := by
  obtain ⟨P,hP⟩ := modLocal_prefix_exact hZ
  have hLocal := (nativeSpec_eval m (pairEnv r x) (fun i=>if i=0 then Z else Y)).mp hY
  have hActual := packed_NativeLocal P hP hm x hr
  have he := nativeLocal_unique m x r Z Y _ hLocal hActual
  rw [he]
  exact packedFromRaw_checked _ hm x hr

/-- An enriched native certificate carries the projected modular prefix
    explicitly alongside the packed physical table. Both are constrained
    by bounded old-language formulas; no hidden recurrence evaluation. -/
def nativeEnriched (m : Nat) : FullFormula :=
  .someS (.someS (.bounded (.and (modAt m 2 1)
    (subBound NTerm.var (fun i=>if i=0 then 1 else 0) (nativeSpec m)))))

theorem nativeEnriched_iff (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat)
    (n : NEnv M) (s : SEnv M) :
    Holds M n s (nativeEnriched m) ↔ Holds M n s (modal m) := by
  constructor
  · intro h
    obtain ⟨Z,Y,hZ,hY⟩ := h
    refine ⟨Z,?_⟩
    exact (modAt_general M m 1 0 n (push Z s)).mpr
      ((modAt_general M m 2 1 n (push Y (push Z s))).mp hZ)
  · intro h
    obtain ⟨Z,hZ⟩ := h
    obtain ⟨Y,hY⟩ := nativeSpec_build M HV m n Z
    refine ⟨Z,Y,?_,?_⟩
    · exact (modAt_general M m 2 1 n (push Y (push Z s))).mpr
        ((modAt_general M m 1 0 n (push Z s)).mp hZ)
    · rw [eval_subBound]
      have he : subSEnv M (push Y (push Z s)) (fun i=>if i=0 then 1 else 0)=
        (fun i=>if i=0 then Z else Y) := by
        funext i; by_cases h : i=0 <;> simp [subSEnv,h,push]
      rw [he]
      exact hY

end ATGPaperIIINativeScanFormula
#print axioms ATGPaperIIINativeScanFormula.rankRaw_length
#print axioms ATGPaperIIINativeScanFormula.fixedOne_eval
#print axioms ATGPaperIIINativeScanFormula.nativeSpec_build
#print axioms ATGPaperIIINativeScanFormula.fixedOne_eval_model
#print axioms ATGPaperIIINativeScanFormula.nativeSpec_eval
#print axioms ATGPaperIIINativeScanFormula.stateFlag_exact
#print axioms ATGPaperIIINativeScanFormula.stateN_bound
#print axioms ATGPaperIIINativeScanFormula.blankWire_length
#print axioms ATGPaperIIINativeScanFormula.blankWire_bit
#print axioms ATGPaperIIINativeScanFormula.replicate_cat
#print axioms ATGPaperIIINativeScanFormula.encode_replicate_zero
#print axioms ATGPaperIIINativeScanFormula.encode_blank_wire
#print axioms ATGPaperIIINativeScanFormula.rowsFromRaw_blank
#print axioms ATGPaperIIINativeScanFormula.list_range_codec
#print axioms ATGPaperIIINativeScanFormula.packed_flat
#print axioms ATGPaperIIINativeScanFormula.flatMap_bit
#print axioms ATGPaperIIINativeScanFormula.nativeRowBits_exact
#print axioms ATGPaperIIINativeScanFormula.rank_index
#print axioms ATGPaperIIINativeScanFormula.packed_NativeLocal
#print axioms ATGPaperIIINativeScanFormula.nativeLocal_length
#print axioms ATGPaperIIINativeScanFormula.nativeLocal_unique
#print axioms ATGPaperIIINativeScanFormula.nativeSpec_actual
#print axioms ATGPaperIIINativeScanFormula.nativeEnriched_iff
