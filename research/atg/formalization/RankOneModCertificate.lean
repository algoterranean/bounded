import PaperIIINativeOnly

/-! A genuinely single-string normalized rank-one matrix certificate.
The chart coordinate is 0; q-state row bits are the following coordinates.
Dense matrix addresses are polynomial; the final marker is separate. -/
namespace ATG.RankOneModCertificate
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIINativeOnly

def ar (m : Nat) (r : E) : E := mul (succ r) (numeral m)
def dim (m : Nat) (r : E) : E := succ (ar m r)
def cp (m : Nat) (i a : E) : E := succ (addr m i a)
def idx (m : Nat) (r i j : E) : E := add (mul i (dim m r)) j
def areaM (M : Model) (m : Nat) (r : M.Num) := M.mul (suc M r) (nv M m)
def dimM (M : Model) (m : Nat) (r : M.Num) := suc M (areaM M m r)
def cpM (M : Model) (m : Nat) (i a : M.Num) := suc M (M.add (M.mul i (nv M m)) a)
def idxM (M : Model) (m : Nat) (r i j : M.Num) := M.add (M.mul i (dimM M m r)) j

/-- Exactly the actual modular recurrence, reading the normalized matrix
first row instead of a separate prefix certificate. -/
def pointMod (m : Nat) : Formula :=
  let r:=free 0
  (and (bit (cp m zero zero) 1)
    (and (all r fun i=>existsN (numeral m) fun a=>and (lt a (numeral m))
      (all (numeral m) fun z=>imp (lt z (numeral m))
        (iff (bit (cp m i z) 1) (eq a z))))
      (all r fun i=>imp (lt i r)
        (all (numeral m) fun a=>imp (lt a (numeral m))
          (all (numeral m) fun b=>imp (lt b (numeral m))
            (imp (and (bit (cp m i a) 1) (bit (cp m (succ i) b) 1))
              (nextRel m i a b))))))) 0

def rankLayout (m : Nat) : Formula :=
  let r:=free 0
  let b:=mul (dim m r) (dim m r)
  (and (le (len 1) (succ b)) (and (bit b 1)
    (and (bit zero 1)
      (all (ar m r) fun i=>all (ar m r) fun j=>
        iff (bit (idx m r i j) 1) (and (bit i 1) (bit j 1)))))) 0

def rankSpec (m : Nat) : Formula := .and (pointMod m) (rankLayout m)
def rankOnly (m : Nat) : FullFormula :=
  .someS (.bounded (subBound NTerm.var (fun i=>if i=0 then 1 else 0) (rankSpec m)))

/-- Extraction constructs the ordinary marked prefix from the first row. -/
def projectBit (m : Nat) (u r : E) : P :=
  or (eq u (ar m r)) (and (lt u (ar m r)) (bit (succ u) 1))

def PrefixRel (M : Model) (m : Nat) (r : M.Num) (Z W : M.Str) : Prop :=
  ∀ i, M.le i r→∀ a,strict M a (nv M m)→
    (M.bit (M.add (M.mul i (nv M m)) a) Z ↔ M.bit (cpM M m i a) W)

theorem extractPrefix (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat)
    (n : NEnv M) (s : SEnv M) : ∃ Z,
      M.length Z=suc M (areaM M m (n 0)) ∧ M.bit (areaM M m (n 0)) Z ∧
      PrefixRel M m (n 0) Z (s 1) := by
  let F := basic_facts M HV s
  let b := suc M (areaM M m (n 0))
  obtain ⟨Z,hZ,he⟩ := comprehension_of_satisfies M HV ((projectBit m (free 0) (free 1)) 0) n s b
  simp only [projectBit,ar,addr,free,eq,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    add,mul,one,succ,numeral,Eval,evalTerm,push,b,areaM,evalNatTerm_generic] at he
  have hm := (he _ (by exact ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩)).2 (Or.inl rfl)
  refine ⟨Z,?_,hm,?_⟩
  · exact F.B7 _ _ hZ (suc_le_of_strict F _ _ (F.L1 _ _ hm))
  · intro i hi a ha
    have hinside := rect_inside F HV s i (n 0) a m hi ha
    have hh := he _ (strict_le_trans F HV s _ _ _ hinside (le_suc F _ _ (le_refl F _)))
    change _ ↔ M.bit (suc M (M.add (M.mul i (nv M m)) a)) (s 1)
    exact ⟨fun h=>((hh.mp h).resolve_left hinside.2).2,
      fun h=>hh.mpr (Or.inr ⟨hinside,h⟩)⟩

theorem pointMod_iff (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat) (hm : 0<m)
    (n : NEnv M) (X W Z : M.Str)
    (hl : M.length Z=suc M (areaM M m (n 0)))
    (hmark : M.bit (areaM M m (n 0)) Z) (h : PrefixRel M m (n 0) Z W) :
    Eval M n (fun i=>if i=0 then X else W) (pointMod m) ↔
    Eval M n (fun i=>if i=0 then X else Z) (modFormula m) := by
  let F := basic_facts M HV (fun _=>X)
  have hz := h M.zero (F.B9 _) M.zero (nv_strict F 0 m hm)
  simp only [pointMod,modFormula,cp,cpM,nextRel,addr,all,existsN,free,len,eq,lt,bit,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,iff,PaperI.NativeFormula.not,
    add,mul,zero,one,succ,numeral,Eval,evalTerm,push,evalNatTerm_generic,
    if_true,if_false,Nat.one_ne_zero]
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

/-- Chart vector v=(1,Z[0],...,Z[A−1]); matrix is vvᵀ. -/
def vectorBit (m : Nat) (i r : E) : P :=
  or (eq i zero) (existsN (ar m r) fun j=>and (lt j (ar m r))
    (and (eq i (succ j)) (bit j 1)))

def matrixBit (m : Nat) (u r : E) : P :=
  or (eq u (mul (dim m r) (dim m r)))
    (existsN (ar m r) fun i=>existsN (ar m r) fun j=>
      and (eq u (idx m r i j))
        (and (vectorBit m i r) (vectorBit m j r)))

def Vec (M : Model) (m : Nat) (r i : M.Num) (Z : M.Str) : Prop :=
  i=M.zero ∨ ∃ j, M.le j (areaM M m r) ∧ strict M j (areaM M m r) ∧
    i=suc M j ∧ M.bit j Z

def Layout (M : Model) (m : Nat) (r : M.Num) (W : M.Str) : Prop :=
  M.le (M.length W) (suc M (M.mul (dimM M m r) (dimM M m r))) ∧
  M.bit (M.mul (dimM M m r) (dimM M m r)) W ∧ M.bit M.zero W ∧
  ∀ i, M.le i (areaM M m r)→∀ j,M.le j (areaM M m r)→
    (M.bit (idxM M m r i j) W ↔ M.bit i W ∧ M.bit j W)

theorem layout_semantics (m : Nat) (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s (rankLayout m) ↔ Layout M m (n 0) (s 1) := by
  simp only [rankLayout,Layout,ar,dim,idx,idxM,dimM,areaM,all,free,len,le,bit,imp,iff,
    PaperI.NativeFormula.and,add,mul,one,succ,numeral,Eval,evalTerm,push,evalNatTerm_generic]
  constructor
  · rintro ⟨hl,hm,hz,h⟩
    exact ⟨hl,hm,hz,fun i hi j hj=>⟨(h i hi j hj).1,(h i hi j hj).2⟩⟩
  · rintro ⟨hl,hm,hz,h⟩
    exact ⟨hl,hm,hz,fun i hi j hj=>⟨(h i hi j hj).mp,(h i hi j hj).mpr⟩⟩

theorem buildMatrix (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat)
    (n : NEnv M) (s : SEnv M) : ∃ W,
    Layout M m (n 0) W ∧ PrefixRel M m (n 0) (s 1) W := by
  let F := basic_facts M HV s
  let r := n 0
  let A := areaM M m r
  let D := dimM M m r
  let b := suc M (M.mul D D)
  obtain ⟨W,hW,h⟩ := comprehension_of_satisfies M HV ((matrixBit m (free 0) (free 1)) 0) n s b
  have he (u : M.Num) (hu : strict M u b) :
      M.bit u W ↔ u=M.mul D D ∨ ∃ i,M.le i A ∧ ∃ j,M.le j A ∧
        u=idxM M m r i j ∧ (Vec M m r i (s 1) ∧ Vec M m r j (s 1)) := by
    have hh := h u hu
    simpa only [matrixBit,vectorBit,Vec,idx,idxM,ar,dim,areaM,dimM,suc,strict,r,A,D,
      free,all,existsN,bit,eq,lt,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      add,mul,one,succ,numeral,zero,Eval,evalTerm,push,evalNatTerm_generic] using hh
  have hmark : M.bit (M.mul D D) W :=
    (he _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  have hrow (i j : M.Num) (hi : M.le i A) (hj : M.le j A) :
      M.bit (idxM M m r i j) W ↔ Vec M m r i (s 1) ∧ Vec M m r j (s 1) := by
    have hjD : strict M j D := (F.B11 j A).mp hj
    have hA : strict M (idxM M m r i j) (M.mul D D) :=
      rect_inside_general F HV s i A j D hi hjD
    rw [he _ (strict_le_trans F HV s _ _ _ hA (le_suc F _ _ (le_refl F _)))]
    constructor
    · rintro (hbad|⟨i',hiA,j',hjA,hh,hv⟩)
      · exact False.elim (hA.2 hbad)
      · have hja : strict M j' D := (F.B11 j' A).mp hjA
        obtain ⟨hie,hje⟩ := rect_unique_general F HV s i i' j j' D hjD hja hh
        rwa [←hie,←hje] at hv
    · intro hv
      exact Or.inr ⟨i,hi,j,hj,rfl,hv⟩
  have hzero : M.le M.zero A := F.B9 _
  have hfirst (j : M.Num) (hj : M.le j A) :
      M.bit j W ↔ Vec M m r j (s 1) := by
    have hh := hrow M.zero j hzero hj
    change M.bit (M.add (M.mul M.zero D) j) W ↔ _ at hh
    rw [zero_mul F HV s,zero_add F HV s] at hh
    exact hh.trans ⟨fun h=>h.2,fun h=>⟨Or.inl rfl,h⟩⟩
  refine ⟨W,⟨hW,hmark,(hfirst _ hzero).mpr (Or.inl rfl),?_⟩,?_⟩
  · intro i hi j hj
    rw [hrow _ _ hi hj,hfirst _ hi,hfirst _ hj]
  · intro i hi a ha
    let u := M.add (M.mul i (nv M m)) a
    have hu : strict M u A := rect_inside F HV s i r a m hi ha
    have hu' : M.le (suc M u) A := suc_le_of_strict F _ _ hu
    change M.bit u (s 1) ↔ M.bit (suc M u) W
    rw [hfirst _ hu']
    constructor
    · intro hbit
      exact Or.inr ⟨u,hu.1,hu,rfl,hbit⟩
    · rintro (hbad|⟨j,hj,hj',hh,hbit⟩)
      · exact False.elim (F.B1 _ hbad)
      · have heq := F.B2 _ _ hh
        simpa [heq] using hbit

theorem rankOnly_iff (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat) (hm : 0<m)
    (n : NEnv M) (s : SEnv M) : Holds M n s (rankOnly m) ↔ Holds M n s (modal m) := by
  constructor
  · rintro ⟨W,hW⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) (rankSpec m)) at hW
    rw [eval_subBound] at hW
    have hs : subSEnv M (push W s) (fun i=>if i=0 then 1 else 0)=
        (fun i=>if i=0 then s 0 else W) := by
      funext i; by_cases he : i=0 <;> simp [subSEnv,push,he]
    rw [hs] at hW
    have hmod : Eval M n (fun i=>if i=0 then s 0 else W) (pointMod m) := hW.1
    obtain ⟨Z,hl,hmark,h⟩ := extractPrefix M HV m n (fun i=>if i=0 then s 0 else W)
    have hz := (pointMod_iff M HV m hm n (s 0) W Z hl hmark h).mp hmod
    exact ⟨Z,(modAt_general M m 1 0 n (push Z s)).mpr hz⟩
  · rintro ⟨Z,hZ⟩
    have hmZ := (modAt_general M m 1 0 n (push Z s)).mp hZ
    have hmod := (ATGPaperIIIV0Mod.mod_semantics (basic_facts M HV s) m hm n
        (fun i=>if i=0 then s 0 else Z)).mp hmZ
    obtain ⟨W,hW,h⟩ := buildMatrix M HV m n (fun i=>if i=0 then s 0 else Z)
    refine ⟨W,?_⟩
    change Eval M n (push W s) (subBound NTerm.var (fun i=>if i=0 then 1 else 0) (rankSpec m))
    rw [eval_subBound]
    have hs : subSEnv M (push W s) (fun i=>if i=0 then 1 else 0)=
        (fun i=>if i=0 then s 0 else W) := by
      funext i; by_cases he : i=0 <;> simp [subSEnv,push,he]
    rw [hs]
    exact ⟨(pointMod_iff M HV m hm n (s 0) W Z hmod.1 hmod.2.1 h).mpr hmZ,
      (layout_semantics m M n _).mpr hW⟩

#print axioms extractPrefix
#print axioms pointMod_iff
#print axioms layout_semantics
#print axioms buildMatrix
#print axioms rankOnly_iff
end ATG.RankOneModCertificate
