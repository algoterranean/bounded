import PaperIIINativeScanFormula
import PaperIIIV0Mod

namespace ATGPaperIIINativeOnly
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIModSyntax ATGPaperIIINativeScanFormula

def checkpoint (m : Nat) (j a r x : E) : E :=
  add (numeral (rankSize m)) (add (mul (timeBound j) (stride m x r)) (mul (numeral 24) a))

def checkpointM (M : Model) (m : Nat) (j a r x : M.Num) : M.Num :=
  M.add (nv M (rankSize m)) (M.add (M.mul (M.add M.one (M.mul (nv M 24) j))
    (M.add (M.add (nv M (q m+2)) (M.add (M.mul (nv M 24) x) (nv M 2)))
      (M.mul (nv M 8) (suc M (M.add M.one (M.mul (nv M 24) r)))))) (M.mul (nv M 24) a))

def projectionBit (m : Nat) (u r x : E) : P :=
  or (eq u (mul (succ r) (numeral m)))
    (existsN r fun j=>existsN (numeral m) fun a=>and (lt a (numeral m))
      (and (eq u (addr m j a)) (bit (checkpoint m j a r x) 1)))

/-- Free X=0, Y=1; the prefix row information is read from Y at physical checkpoints. -/
def checkpointMod (m : Nat) : Formula :=
  let r:=free 0
  let x:=free 1
  (and (bit (checkpoint m zero zero r x) 1)
    (and
      (all r fun i=>existsN (numeral m) fun a=>and (lt a (numeral m))
        (all (numeral m) fun z=>imp (lt z (numeral m))
          (iff (bit (checkpoint m i z r x) 1) (eq a z))))
      (all r fun i=>imp (lt i r)
        (all (numeral m) fun a=>imp (lt a (numeral m))
          (all (numeral m) fun b=>imp (lt b (numeral m))
            (imp (and (bit (checkpoint m i a r x) 1)
                      (bit (checkpoint m (succ i) b r x) 1)) (nextRel m i a b))))))) 0

def stateFlagY (m : Nat) (t c r x : E) : P :=
  or (and (eq t zero) (eq c zero))
    (existsN r fun j=>existsN (numeral 23) fun k=>existsN (numeral m) fun a=>
      and (lt a (numeral m))
        (and (or (lt j r) (eq k zero))
          (and (eq t (add (add one (mul (numeral 24) j)) k))
            (and (eq c (add (mul (numeral 24) a) k))
              (or (and (lt k (numeral 6)) (bit (checkpoint m j a r x) 1))
                  (and (le (numeral 6) k) (bit (checkpoint m (succ j) a r x) 1)))))))

def rowFlagY (m : Nat) (t c x r : E) : P :=
  or (stateFlagY m t c r x)
    (or (eq c (add (numeral (q m+2)) t))
      (or (eq c (fieldsBase m x))
        (or (eq c (add (fieldsBase m x) (succ (timeBound r))))
          (eq c (add (fieldsBase m x) (mul (numeral 6) (succ (timeBound r))))))))

def nativeBitY (m : Nat) (j r x : E) : P :=
  or (eq j (total m x r))
    (or (fixedOne (trueIndices (rankRaw m)) j)
      (existsN (timeBound r) fun t=>
        existsN (stride m x r) fun c=>and (lt c (stride m x r))
          (and (eq j (add (numeral (rankSize m)) (add (mul t (stride m x r)) c)))
            (rowFlagY m t c x r))))

def nativeOnlySpec (m : Nat) : Formula :=
  let r := free 0
  let x := free 1
  let A := total m x r
  .and (checkpointMod m)
   ((and (le (len 1) (succ A))
    (all (succ A) fun j=>imp (lt j (succ A)) (iff (bit j 1) (nativeBitY m j r x)))) 0)

def nativeOnly (m : Nat) : FullFormula :=
  .someS (.bounded (subBound NTerm.var (fun i=>if i=0 then 1 else 0) (nativeOnlySpec m)))

def CPRel (M : Model) (m : Nat) (r x : M.Num) (Z Y : M.Str) : Prop :=
  ∀ j, M.le j r → ∀ a, strict M a (nv M m) →
    (M.bit (M.add (M.mul j (nv M m)) a) Z ↔ M.bit (checkpointM M m j a r x) Y)

theorem project (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat)
    (n : NEnv M) (s : SEnv M) : ∃ Z,
    M.length Z=suc M (M.mul (suc M (n 0)) (nv M m)) ∧
    M.bit (M.mul (suc M (n 0)) (nv M m)) Z ∧ CPRel M m (n 0) (n 1) Z (s 1) := by
  let F := basic_facts M HV s
  let b := suc M (M.mul (suc M (n 0)) (nv M m))
  obtain ⟨Z,hZ,he⟩ := comprehension_of_satisfies M HV
    ((projectionBit m (free 0) (free 1) (free 2)) 0) n s b
  simp only [projectionBit,checkpoint,stride,fieldsBase,inputWidth,timeBound,
    addr,existsN,free,eq,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    add,mul,one,succ,numeral,Eval,evalTerm,push,
    b,evalNatTerm_generic] at he
  have hm := (he _ (by exact ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩)).2 (Or.inl rfl)
  refine ⟨Z,?_,hm,?_⟩
  · exact F.B7 _ _ hZ (suc_le_of_strict F _ _ (F.L1 _ _ hm))
  · intro j hj a ha
    have hi := rect_inside F HV s j (n 0) a m hj ha
    have hh := he _ (strict_le_trans F HV s _ _ _ hi (le_suc F _ _ (le_refl F _)))
    constructor
    · intro hz
      rcases hh.1 hz with heq|⟨i,hi,z,_,hz,heq,hbit⟩
      · exact False.elim (hi.2 heq)
      · obtain ⟨hij,haz⟩ := rect_unique F HV s j i a z m ha hz heq
        subst i; subst z
        exact hbit
    · intro hy
      exact hh.2 (Or.inr ⟨j,hj,a,ha.1,ha,rfl,hy⟩)

theorem mod_checkpoint_iff (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat)
    (hm : 0<m) (n : NEnv M) (X Y Z : M.Str)
    (hl : M.length Z=suc M (M.mul (suc M (n 0)) (nv M m)))
    (hmark : M.bit (M.mul (suc M (n 0)) (nv M m)) Z)
    (h : CPRel M m (n 0) (n 1) Z Y) :
    Eval M n (fun i=>if i=0 then X else Y) (checkpointMod m) ↔
    Eval M n (fun i=>if i=0 then X else Z) (modFormula m) := by
  let F := basic_facts M HV (fun _=>X)
  have hz := h M.zero (F.B9 _) M.zero (nv_strict F 0 m hm)
  simp only [checkpointMod,modFormula,checkpoint,stride,fieldsBase,inputWidth,timeBound,nextRel,
    addr,all,existsN,free,len,eq,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    imp,iff,PaperI.NativeFormula.not,add,mul,zero,one,succ,numeral,Eval,evalTerm,push,
    evalNatTerm_generic,if_true,if_false, Nat.one_ne_zero]
  refine ⟨?_,?_⟩
  · rintro ⟨h0,hrow,hstep⟩
    refine ⟨hl,hmark,hz.mpr h0,?_,?_⟩
    · intro i hi
      obtain ⟨a,ha,has,hr⟩ := hrow i hi
      refine ⟨a,ha,has,?_⟩
      intro z hz hz'
      exact ⟨fun hbit=>(hr z hz hz').1 ((h i hi z hz').mp hbit),
        fun he=>(h i hi z hz').mpr ((hr z hz hz').2 he)⟩
    · intro i hi hi' a ha ha' b hb hb' Hbits
      exact hstep i hi hi' a ha ha' b hb hb' ⟨(h i hi a ha').mp Hbits.1,
        (h _ (suc_le_of_strict F _ _ hi') b hb').mp Hbits.2⟩
  · rintro ⟨_,_,h0,hrow,hstep⟩
    refine ⟨hz.mp h0,?_,?_⟩
    · intro i hi
      obtain ⟨a,ha,has,hr⟩ := hrow i hi
      refine ⟨a,ha,has,?_⟩
      intro z hz hz'
      exact ⟨fun hbit=>(hr z hz hz').1 ((h i hi z hz').mpr hbit),
        fun he=>(h i hi z hz').mp ((hr z hz hz').2 he)⟩
    · intro i hi hi' a ha ha' b hb hb' Hbits
      exact hstep i hi hi' a ha ha' b hb hb' ⟨(h i hi a ha').mpr Hbits.1,
        (h _ (suc_le_of_strict F _ _ hi') b hb').mpr Hbits.2⟩

theorem nativeOnly_extract (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat) (hm : 0<m)
    (n : NEnv M) (s : SEnv M) :
    Holds M n s (nativeOnly m) → Holds M n s (modal m) := by
  rintro ⟨Y,hY⟩
  change Eval M n (push Y s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) (nativeOnlySpec m)) at hY
  rw [eval_subBound] at hY
  have hs : subSEnv M (push Y s) (fun i=>if i=0 then 1 else 0)=
      (fun i=>if i=0 then s 0 else Y) := by
    funext i; by_cases he : i=0 <;> simp [subSEnv,push,he]
  rw [hs] at hY
  have hmod : Eval M n (fun i=>if i=0 then s 0 else Y) (checkpointMod m) := hY.1
  obtain ⟨Z,hl,hmark,h⟩ := project M HV m n (fun i=>if i=0 then s 0 else Y)
  have hz := (mod_checkpoint_iff M HV m hm n (s 0) Y Z hl hmark h).mp hmod
  refine ⟨Z,?_⟩
  apply (modAt_general M m 1 0 n (push Z s)).mpr
  exact hz

def timeM (M : Model) (r : M.Num) := M.add M.one (M.mul (nv M 24) r)
def baseM (M : Model) (m : Nat) (x : M.Num) :=
  M.add (nv M (q m+2)) (M.add (M.mul (nv M 24) x) (nv M 2))
def strideM (M : Model) (m : Nat) (r x : M.Num) :=
  M.add (baseM M m x) (M.mul (nv M 8) (suc M (timeM M r)))
def totalM (M : Model) (m : Nat) (r x : M.Num) :=
  M.add (nv M (rankSize m)) (M.mul (suc M (timeM M r)) (strideM M m r x))

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem scale_strict (a b : M.Num) (k : Nat) (hk : 0<k) (h : strict M a b) :
    strict M (M.mul (nv M k) a) (M.mul (nv M k) b) := by
  refine ⟨mul_mono_left F HV s _ _ _ h.1,?_⟩
  intro he
  obtain ⟨k',hk'⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k≠0)
  subst k
  rw [mul_comm F HV s (nv M (k'+1)) a,mul_comm F HV s (nv M (k'+1)) b] at he
  change M.mul a (suc M (nv M k'))=M.mul b (suc M (nv M k')) at he
  rw [F.B6,F.B6] at he
  have hs := add_strict_left F HV s a b (M.mul a (nv M k')) h
  exact hs.2 (F.B7 _ _ (hs.1) (he ▸ add_le_add_right F HV s _ _ b (scale_mono F HV s _ _ k' h.1)))

theorem cp_col_bound (m : Nat) (a : M.Num) (ha : strict M a (nv M m)) :
    strict M (M.mul (nv M 24) a) (nv M (q m+2)) := by
  have h := scale_strict F HV s a (nv M m) 24 (by decide) ha
  rw [nv_mul F] at h
  exact strict_le_trans F HV s _ _ _ h (nv_le F _ _ (by unfold q; omega))

theorem cp_time_bound (j r : M.Num) (hj : M.le j r) :
    M.le (timeM M j) (timeM M r) :=
  add_le_add_left F HV s _ _ _ (mul_mono_left F HV s _ _ _ hj)

theorem cp_col_stride (m : Nat) (a x r : M.Num) (ha : strict M a (nv M m)) :
    strict M (M.mul (nv M 24) a) (strideM M m r x) :=
  strict_le_trans F HV s _ _ _ (cp_col_bound F HV s m a ha)
    (le_trans F HV s _ _ _ (F.B8 _ _) (F.B8 _ _))

theorem cp_inside (m : Nat) (j a r x : M.Num) (hj : M.le j r) (ha : strict M a (nv M m)) :
    strict M (checkpointM M m j a r x) (totalM M m r x) := by
  apply add_strict_left F HV s
  exact rect_inside_general F HV s _ _ _ _ (cp_time_bound F HV s j r hj) (cp_col_stride F HV s m a x r ha)

omit HV s in
theorem cp_not_rank (m : Nat) (j a r x : M.Num) (k : Nat) (hk : k∈trueIndices (rankRaw m)) :
    checkpointM M m j a r x ≠ nv M k := by
  have hk' : k<rankSize m := by
    unfold trueIndices at hk
    rw [List.mem_filter,List.mem_range,rankRaw_length] at hk
    exact hk.1
  exact fun he=> (nv_strict F k _ hk').2 (F.B7 _ _ (nv_le F _ _ (by omega)) (he ▸ F.B8 _ _))
omit F HV s in
theorem fixedOne_general (L : List Nat) (j : M.Num) (n : NEnv M) (u : SEnv M) :
    Eval M (push j n) u (fixedOne L (fun e=>.var (e-1)) 1) ↔ ∃ k∈L,j=nv M k := by
  induction L with
  | nil=>simp [fixedOne,Eval]
  | cons k ks ih=>
    simp only [fixedOne,PaperI.NativeFormula.or,eq,numeral,Eval,evalTerm,push,evalNatTerm_generic]
    change (j=nv M k ∨ Eval M (push j n) u (fixedOne ks (fun e=>.var (e-1)) 1)) ↔ _
    rw [ih]
    simp [List.mem_cons,or_and_right,exists_or]

theorem cp_state_unique (j a i k b : M.Num) (hk : M.le k (nv M 23))
    (ht : timeM M j=M.add (timeM M i) k)
    (hc : M.mul (nv M 24) a=M.add (M.mul (nv M 24) b) k) :
    j=i ∧ k=M.zero ∧ a=b := by
  have hkl : strict M k (nv M 24) :=
    le_strict_trans F HV s _ _ _ hk (nv_strict F 23 24 (by decide))
  unfold timeM at ht
  rw [add_assoc F HV s] at ht
  have ht' := add_cancel_left F HV s _ _ _ ht
  rw [mul_comm F HV s (nv M 24) j, mul_comm F HV s (nv M 24) i,
    ← F.B3 (M.mul j (nv M 24))] at ht'
  obtain ⟨hji,h0k⟩ := rect_unique F HV s j i M.zero k 24 (nv_strict F 0 24 (by decide)) hkl ht'
  rw [← h0k,F.B3,mul_comm F HV s (nv M 24) a,mul_comm F HV s (nv M 24) b] at hc
  have he : M.add (M.mul a (nv M 24)) M.zero=M.add (M.mul b (nv M 24)) M.zero := by rw [hc]
  exact ⟨hji,h0k.symm,(rect_unique F HV s a b M.zero M.zero 24
    (nv_strict F 0 24 (by decide)) (nv_strict F 0 24 (by decide)) he).1⟩

theorem cp_relation (m : Nat) (n : NEnv M) (Z Y : M.Str)
    (hY : Eval M n (fun i=>if i=0 then Z else Y) (nativeSpec m)) :
    CPRel M m (n 0) (n 1) Z Y := by
  intro j hj a ha
  let x := n 1
  let r := n 0
  let t := timeM M j
  let c := M.mul (nv M 24) a
  let u := checkpointM M m j a r x
  have hcol := cp_col_bound F HV s m a ha
  have hstride := cp_col_stride F HV s m a x r ha
  have htime := cp_time_bound F HV s j r hj
  have hins := cp_inside F HV s m j a r x hj ha
  have hs : strict M u (suc M (totalM M m r x)) :=
    strict_le_trans F HV s _ _ _ hins (le_suc F _ _ (le_refl F _))
  simp only [nativeSpec,nativeBit,rowFlag,stateFlag,total,stride,fieldsBase,inputWidth,timeBound,
    all,existsN,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,
    add,mul,zero,one,succ,numeral,addr,Eval,evalTerm,push,evalNatTerm_generic,Nat.one_ne_zero,
    if_true,if_false] at hY
  have H := hY.2 u hs.1 hs
  rw [fixedOne_general] at H
  constructor
  · intro hz
    apply H.2
    right; right
    refine ⟨t,htime,c,hstride.1,hstride,rfl,?_⟩
    left; right
    refine ⟨j,hj,M.zero,F.B9 _,a,ha.1,ha,Or.inr rfl,?_,?_,?_⟩
    · exact (F.B3 _).symm
    · exact (F.B3 _).symm
    · exact Or.inl ⟨nv_strict F 0 6 (by decide),hz⟩
  · intro hy
    rcases H.1 hy with htot|⟨k,hk,he⟩|⟨t',ht',c',_,hc',he,hrow⟩
    · exact False.elim (hins.2 htot)
    · exact False.elim (cp_not_rank F m j a r x k hk he)
    · have he' := add_cancel_left F HV s _ _ _ he
      obtain ⟨hte,hce⟩ := rect_unique_general F HV s t t' c c' (strideM M m r x) hstride hc' he'
      subst t'; subst c'
      rcases hrow with hstate|hin|hb|hh|hout
      · rcases hstate with ⟨ht0,_⟩|⟨i,hi,k,hk,b,_,hb,_,ht,hc,hdata⟩
        · exact False.elim ((F.B1 (M.mul (nv M 24) j)) ((add_comm F HV s _ _).symm.trans ht0))
        · obtain ⟨hji,hk0,hab⟩ := cp_state_unique F HV s j a i k b hk ht hc
          subst i; subst k; subst b
          rcases hdata with hsmall|hbig
          · exact hsmall.2
          · exact False.elim ((nv_strict F 0 6 (by decide)).2 (F.B7 _ _ (F.B9 _) hbig.1))
      · apply False.elim
        apply hcol.2
        apply F.B7 _ _ hcol.1
        change M.le (nv M (q m+2)) c
        rw [hin]
        exact F.B8 _ _
      · apply False.elim
        apply hcol.2
        apply F.B7 _ _ hcol.1
        change M.le (nv M (q m+2)) c
        rw [hb]
        exact F.B8 _ _
      · apply False.elim
        apply hcol.2
        apply F.B7 _ _ hcol.1
        change M.le (nv M (q m+2)) c
        rw [hh]
        exact le_trans F HV s _ _ _ (F.B8 _ _) (F.B8 _ _)
      · apply False.elim
        apply hcol.2
        apply F.B7 _ _ hcol.1
        change M.le (nv M (q m+2)) c
        rw [hout]
        exact le_trans F HV s _ _ _ (F.B8 _ _) (F.B8 _ _)

omit HV s in
theorem native_layout_replace (m : Nat) (n : NEnv M) (X Y Z : M.Str)
    (h : CPRel M m (n 0) (n 1) Z Y)
    (hY : Eval M n (fun i=>if i=0 then Z else Y) (nativeSpec m)) :
    Eval M n (fun i=>if i=0 then X else Y)
      ((and (le (len 1) (succ (total m (free 1) (free 0))))
      (all (succ (total m (free 1) (free 0))) fun j=>
        imp (lt j (succ (total m (free 1) (free 0)))) (iff (bit j 1) (nativeBitY m j (free 0) (free 1))))) 0) := by
  simp only [nativeSpec,nativeBit,nativeBitY,rowFlag,rowFlagY,stateFlag,stateFlagY,checkpoint,
    total,stride,fieldsBase,inputWidth,timeBound,all,existsN,free,len,eq,le,lt,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,add,mul,zero,one,succ,numeral,addr,
    Eval,evalTerm,push,evalNatTerm_generic,Nat.one_ne_zero,if_true,if_false] at hY ⊢
  refine ⟨hY.1,?_⟩
  intro j hj hjs
  have H := hY.2 j hj hjs
  rw [fixedOne_general] at H ⊢
  have h6 : ∀ k : M.Num,M.le (nv M 6) k → k≠M.zero := by
    intro k hk he
    subst k
    exact (nv_strict F 0 6 (by decide)).2 (F.B7 _ _ (F.B9 _) hk)
  constructor
  · intro hy
    rcases H.1 hy with ht|hr|⟨t,ht,c,hc,hcs,he,hrow⟩
    · exact Or.inl ht
    · exact Or.inr (Or.inl hr)
    · refine Or.inr (Or.inr ⟨t,ht,c,hc,hcs,he,?_⟩)
      rcases hrow with hstate|hin|hb|hw|hout
      · left
        rcases hstate with hstart|⟨i,hi,k,hk,a,ha,has,hik,ht,hc,hd⟩
        · exact Or.inl hstart
        · refine Or.inr ⟨i,hi,k,hk,a,ha,has,hik,ht,hc,?_⟩
          rcases hd with ⟨hsmall,hbit⟩|⟨hbig,hbit⟩
          · exact Or.inl ⟨hsmall,(h i hi a has).mp hbit⟩
          · have hi' : strict M i (n 0) := hik.resolve_right (h6 k hbig)
            exact Or.inr ⟨hbig,(h _ (suc_le_of_strict F _ _ hi') a has).mp hbit⟩
      · exact Or.inr (Or.inl hin)
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hw)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hout)))
  · intro hy
    apply H.2
    rcases hy with ht|hr|⟨t,ht,c,hc,hcs,he,hrow⟩
    · exact Or.inl ht
    · exact Or.inr (Or.inl hr)
    · refine Or.inr (Or.inr ⟨t,ht,c,hc,hcs,he,?_⟩)
      rcases hrow with hstate|hin|hb|hw|hout
      · left
        rcases hstate with hstart|⟨i,hi,k,hk,a,ha,has,hik,ht,hc,hd⟩
        · exact Or.inl hstart
        · refine Or.inr ⟨i,hi,k,hk,a,ha,has,hik,ht,hc,?_⟩
          rcases hd with ⟨hsmall,hbit⟩|⟨hbig,hbit⟩
          · exact Or.inl ⟨hsmall,(h i hi a has).mpr hbit⟩
          · have hi' : strict M i (n 0) := hik.resolve_right (h6 k hbig)
            exact Or.inr ⟨hbig,(h _ (suc_le_of_strict F _ _ hi') a has).mpr hbit⟩
      · exact Or.inr (Or.inl hin)
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hw)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hout)))

omit HV s in
theorem native_layout_recover (m : Nat) (n : NEnv M) (X Y Z : M.Str)
    (h : CPRel M m (n 0) (n 1) Z Y)
    (hY : Eval M n (fun i=>if i=0 then X else Y)
      ((and (le (len 1) (succ (total m (free 1) (free 0))))
      (all (succ (total m (free 1) (free 0))) fun j=>
        imp (lt j (succ (total m (free 1) (free 0)))) (iff (bit j 1) (nativeBitY m j (free 0) (free 1))))) 0)) :
    Eval M n (fun i=>if i=0 then Z else Y) (nativeSpec m) := by
  simp only [nativeSpec,nativeBit,nativeBitY,rowFlag,rowFlagY,stateFlag,stateFlagY,checkpoint,
    total,stride,fieldsBase,inputWidth,timeBound,all,existsN,free,len,eq,le,lt,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,add,mul,zero,one,succ,numeral,addr,
    Eval,evalTerm,push,evalNatTerm_generic,Nat.one_ne_zero,if_true,if_false] at hY ⊢
  refine ⟨hY.1,?_⟩
  intro j hj hjs
  have H := hY.2 j hj hjs
  rw [fixedOne_general] at H ⊢
  have h6 : ∀ k : M.Num,M.le (nv M 6) k → k≠M.zero := by
    intro k hk he
    subst k
    exact (nv_strict F 0 6 (by decide)).2 (F.B7 _ _ (F.B9 _) hk)
  constructor
  · intro hy
    rcases H.1 hy with ht|hr|⟨t,ht,c,hc,hcs,he,hrow⟩
    · exact Or.inl ht
    · exact Or.inr (Or.inl hr)
    · refine Or.inr (Or.inr ⟨t,ht,c,hc,hcs,he,?_⟩)
      rcases hrow with hstate|hin|hb|hw|hout
      · left
        rcases hstate with hstart|⟨i,hi,k,hk,a,ha,has,hik,ht,hc,hd⟩
        · exact Or.inl hstart
        · refine Or.inr ⟨i,hi,k,hk,a,ha,has,hik,ht,hc,?_⟩
          rcases hd with ⟨hsmall,hbit⟩|⟨hbig,hbit⟩
          · exact Or.inl ⟨hsmall,(h i hi a has).mpr hbit⟩
          · have hi' : strict M i (n 0) := hik.resolve_right (h6 k hbig)
            exact Or.inr ⟨hbig,(h _ (suc_le_of_strict F _ _ hi') a has).mpr hbit⟩
      · exact Or.inr (Or.inl hin)
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hw)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hout)))
  · intro hy
    apply H.2
    rcases hy with ht|hr|⟨t,ht,c,hc,hcs,he,hrow⟩
    · exact Or.inl ht
    · exact Or.inr (Or.inl hr)
    · refine Or.inr (Or.inr ⟨t,ht,c,hc,hcs,he,?_⟩)
      rcases hrow with hstate|hin|hb|hw|hout
      · left
        rcases hstate with hstart|⟨i,hi,k,hk,a,ha,has,hik,ht,hc,hd⟩
        · exact Or.inl hstart
        · refine Or.inr ⟨i,hi,k,hk,a,ha,has,hik,ht,hc,?_⟩
          rcases hd with ⟨hsmall,hbit⟩|⟨hbig,hbit⟩
          · exact Or.inl ⟨hsmall,(h i hi a has).mp hbit⟩
          · have hi' : strict M i (n 0) := hik.resolve_right (h6 k hbig)
            exact Or.inr ⟨hbig,(h _ (suc_le_of_strict F _ _ hi') a has).mp hbit⟩
      · exact Or.inr (Or.inl hin)
      · exact Or.inr (Or.inr (Or.inl hb))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hw)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr hout)))

omit F HV s in
theorem nativeOnly_iff (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat) (hm : 0<m)
    (n : NEnv M) (s : SEnv M) :
    Holds M n s (nativeOnly m) ↔ Holds M n s (modal m) := by
  constructor
  · exact nativeOnly_extract M HV m hm n s
  · intro h
    obtain ⟨Z,hZ⟩ := h
    have hmZ := (modAt_general M m 1 0 n (push Z s)).mp hZ
    have hmod := (ATGPaperIIIV0Mod.mod_semantics (basic_facts M HV s) m hm n
      (fun i=>if i=0 then s 0 else Z)).mp hmZ
    obtain ⟨Y,hY⟩ := nativeSpec_build M HV m n Z
    have hCP := cp_relation (basic_facts M HV s) HV s m n Z Y hY
    refine ⟨Y,?_⟩
    change Eval M n (push Y s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) (nativeOnlySpec m))
    rw [eval_subBound]
    have hs : subSEnv M (push Y s) (fun i=>if i=0 then 1 else 0)=
        (fun i=>if i=0 then s 0 else Y) := by
      funext i; by_cases he : i=0 <;> simp [subSEnv,push,he]
    rw [hs]
    exact ⟨(mod_checkpoint_iff M HV m hm n (s 0) Y Z hmod.1 hmod.2.1 hCP).mpr hmZ,
      native_layout_replace (basic_facts M HV s) m n (s 0) Y Z hCP hY⟩

omit F HV s in
theorem nativeOnlySpec_project (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat)
    (hm : 0<m) (n : NEnv M) (X Y : M.Str)
    (hY : Eval M n (fun i=>if i=0 then X else Y) (nativeOnlySpec m)) :
    ∃ Z, Eval M n (fun i=>if i=0 then X else Z) (modFormula m) ∧
      Eval M n (fun i=>if i=0 then Z else Y) (nativeSpec m) := by
  obtain ⟨Z,hl,hmark,hCP⟩ := project M HV m n (fun i=>if i=0 then X else Y)
  refine ⟨Z,(mod_checkpoint_iff M HV m hm n X Y Z hl hmark hCP).mp hY.1,?_⟩
  exact native_layout_recover (basic_facts M HV (fun _=>X)) m n X Y Z hCP hY.2

omit F HV s in
def GuardedNative (M : Model) (G : NEnv M→Prop) (m : Nat) : Prop :=
  ∀ n, G n → ∀ s,Holds M n s (nativeOnly m)

omit F HV s in
theorem guardedNative_iff (M : Model) (HV : Satisfies M V0.Axiom) (G : NEnv M→Prop)
    (m : Nat) (hm : 0<m) :
    GuardedNative M G m ↔ GuardedMod M G m := by
  constructor
  · intro h n hg s
    exact (nativeOnly_iff M HV m hm n s).mp (h n hg s)
  · intro h n hg s
    exact (nativeOnly_iff M HV m hm n s).mpr (h n hg s)

omit F HV s in
theorem guardedNative_product (M : Model) (HV : Satisfies M V0.Axiom) (G : NEnv M→Prop)
    (m k : Nat) (hm : 0<m) (hk : 0<k) :
    GuardedNative M G (m*k) ↔ GuardedNative M G m ∧ GuardedNative M G k := by
  rw [guardedNative_iff M HV G _ (Nat.mul_pos hm hk),guardedNative_iff M HV G m hm,
    guardedNative_iff M HV G k hk]
  exact ATGPaperIIIV0Mod.product_guarded_iff_V0 M G m k hm hk HV

omit F HV s in
theorem guardedNative_power (M : Model) (HV : Satisfies M V0.Axiom) (G : NEnv M→Prop)
    (m e : Nat) (hm : 0<m) :
    GuardedNative M G (m^(e+1)) ↔ GuardedNative M G m := by
  rw [guardedNative_iff M HV G _ (Nat.pow_pos hm),guardedNative_iff M HV G m hm]
  exact ATGPaperIIIV0Mod.primePower_guarded_iff_V0 M G m e hm HV

end ATGPaperIIINativeOnly
#print axioms ATGPaperIIINativeOnly.project
#print axioms ATGPaperIIINativeOnly.mod_checkpoint_iff
#print axioms ATGPaperIIINativeOnly.nativeOnly_extract
#print axioms ATGPaperIIINativeOnly.scale_strict
#print axioms ATGPaperIIINativeOnly.cp_col_bound
#print axioms ATGPaperIIINativeOnly.cp_time_bound
#print axioms ATGPaperIIINativeOnly.cp_col_stride
#print axioms ATGPaperIIINativeOnly.cp_inside
#print axioms ATGPaperIIINativeOnly.cp_not_rank
#print axioms ATGPaperIIINativeOnly.fixedOne_general
#print axioms ATGPaperIIINativeOnly.cp_state_unique
#print axioms ATGPaperIIINativeOnly.cp_relation
#print axioms ATGPaperIIINativeOnly.native_layout_replace
#print axioms ATGPaperIIINativeOnly.native_layout_recover
#print axioms ATGPaperIIINativeOnly.nativeOnly_iff
#print axioms ATGPaperIIINativeOnly.nativeOnlySpec_project
#print axioms ATGPaperIIINativeOnly.guardedNative_iff
#print axioms ATGPaperIIINativeOnly.guardedNative_product
#print axioms ATGPaperIIINativeOnly.guardedNative_power
