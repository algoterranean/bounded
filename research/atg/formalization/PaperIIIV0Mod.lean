import PaperIIIV0Arith

namespace ATGPaperIIIV0Mod
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIModEntail ATGPaperIIIModSyntax PaperI.NativeFormula

def index (M : Model) (i : M.Num) (m z : Nat) : M.Num :=
  M.add (M.mul i (nv M m)) (nv M z)

def area (M : Model) (r : M.Num) (m : Nat) : M.Num :=
  M.mul (suc M r) (nv M m)

def ModSem (M : Model) (m : Nat) (r : M.Num) (X Z : M.Str) : Prop :=
  M.length Z=suc M (area M r m) ∧ M.bit (area M r m) Z ∧ M.bit (index M M.zero m 0) Z ∧
  (∀ i, M.le i r→∃ a<m,∀ z<m,M.bit (index M i m z) Z ↔ a=z) ∧
  (∀ i, strict M i r→∀ a<m,∀ b<m,
    M.bit (index M i m a) Z→M.bit (index M (suc M i) m b) Z→
    (M.bit i X→b=(a+1)%m) ∧ (¬M.bit i X→b=a))

variable {M : Model} (F : BasicFacts M)
include F

theorem numeral_eq (a b : Nat) : nv M a=nv M b ↔ a=b := by
  constructor
  · intro h; by_cases he : a=b; exact he; exact False.elim (nv_ne F a b he h)
  · rintro rfl; rfl

theorem numeral_le (a b : Nat) : M.le (nv M a) (nv M b) ↔ a≤b := by
  constructor
  · intro h; by_cases he : a≤b
    · exact he
    · have hb := nv_strict F b a (by omega)
      exact False.elim (hb.2 (F.B7 _ _ hb.1 h))
  · exact nv_le F _ _

theorem numeral_lt (a b : Nat) : strict M (nv M a) (nv M b) ↔ a<b := by
  constructor
  · intro h
    have ha := (numeral_le F a b).mp h.1
    have hb : a≠b := fun he=>h.2 ((numeral_eq F a b).mpr he)
    omega
  · exact nv_strict F a b

theorem mod_semantics (m : Nat) (_hm : 0<m) (n : NEnv M) (s : SEnv M) :
    Eval M n s (modFormula m) ↔ ModSem M m (n 0) (s 0) (s 1) := by
  simp only [modFormula,addr,nextRel,ModSem,index,area,suc,nv,Eval,evalTerm,push,
    all,existsN,free,len,eq,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,evalNatTerm_generic]
  -- Keep model arithmetic separate from meta-Nat arithmetic.
  constructor
  · rintro ⟨hLen,hMark,hZero,hRow,hStep⟩
    refine ⟨hLen,hMark,hZero,?_,?_⟩
    · intro i hi
      obtain ⟨a,_,ha,hz⟩ := hRow i hi
      obtain ⟨A,hA,he⟩ := numeral_strict_exhaust F a m ha
      refine ⟨A,hA,?_⟩
      intro z hz'
      have hh := (numeral_lt F z m).mpr hz'
      have hr := hz (nv M z) hh.1 hh
      constructor
      · intro hbit
        exact (numeral_eq F A z).mp (he ▸ hr.1 hbit)
      · intro he'
        apply hr.2
        rw [he,he']
    · intro i hi a ha b hb h1 h2
      have hna := (numeral_lt F a m).mpr ha
      have hnb := (numeral_lt F b m).mpr hb
      have H := hStep i hi.1 hi (nv M a) hna.1 hna (nv M b) hnb.1 hnb ⟨h1,h2⟩
      refine ⟨?_,?_⟩
      · intro hx
        rcases H.1 hx with ⟨hsmall,he⟩|⟨hwrap,he⟩
        · have ht : a+1<m := (numeral_lt F (a+1) m).mp hsmall
          rw [Nat.mod_eq_of_lt ht]
          exact (numeral_eq F b (a+1)).mp he
        · have ht : a+1=m := (numeral_eq F _ _).mp hwrap
          rw [ht,Nat.mod_self]
          exact (numeral_eq F b 0).mp he
      · intro hx
        exact (numeral_eq F b a).mp (H.2 hx)
  · rintro ⟨hLen,hMark,hZero,hRow,hStep⟩
    refine ⟨hLen,hMark,hZero,?_,?_⟩
    · intro i hi
      obtain ⟨a,ha,hz⟩ := hRow i hi
      have hna := (numeral_lt F a m).mpr ha
      refine ⟨nv M a,hna.1,hna,?_⟩
      intro z _ hz'
      obtain ⟨b,hb,he⟩ := numeral_strict_exhaust F z m hz'
      rw [he]
      exact ⟨fun hbit=>(numeral_eq F a b).mpr ((hz b hb).mp hbit),
        fun hnum=>(hz b hb).mpr ((numeral_eq F a b).mp hnum)⟩
    · intro i _ hi a _ ha b _ hb hbits
      obtain ⟨A,hA,heA⟩ := numeral_strict_exhaust F a m ha
      obtain ⟨B,hB,heB⟩ := numeral_strict_exhaust F b m hb
      subst a; subst b
      have H := hStep i hi A hA B hB hbits.1 hbits.2
      refine ⟨?_,?_⟩
      · intro hx
        have h := H.1 hx
        by_cases he : A+1<m
        · rw [Nat.mod_eq_of_lt he] at h
          exact Or.inl ⟨(numeral_lt F (A+1) m).mpr he,(numeral_eq F B (A+1)).mpr h⟩
        · have hw : A+1=m := by omega
          rw [hw,Nat.mod_self] at h
          exact Or.inr ⟨(numeral_eq F _ _).mpr hw,(numeral_eq F B 0).mpr h⟩
      · intro hx
        exact (numeral_eq F B A).mpr (H.2 hx)

def CarrySem (M : Model) (m : Nat) (r : M.Num) (X Z C : M.Str) : Prop :=
  M.le (M.length C) (suc M r) ∧
  ∀ j,strict M j (suc M r)→
    (M.bit j C ↔ j=r ∨ (strict M j r ∧ M.bit j X ∧ M.bit (index M j m (m-1)) Z))

omit F in
theorem carry_semantics (m : Nat) (n : NEnv M) (s : SEnv M) :
    Eval M n s (carrySpec m) ↔ CarrySem M m (n 0) (s 0) (s 1) (s 2) := by
  simp only [carrySpec,carryBit,CarrySem,index,suc,nv,Eval,evalTerm,push,
    all,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    imp,iff,add,mul,one,succ,numeral,addr,evalNatTerm_generic]
  constructor
  · rintro ⟨h,H⟩
    exact ⟨h,fun j hj=>⟨(H j hj.1 hj).1,(H j hj.1 hj).2⟩⟩
  · rintro ⟨h,H⟩
    exact ⟨h,fun j _ hj=>⟨(H j hj).mp,(H j hj).mpr⟩⟩

def CombineSem (M : Model) (m p : Nat) (r : M.Num) (Z V W : M.Str) : Prop :=
  M.le (M.length W) (suc M (area M r (m*p))) ∧
  ∀ j,strict M j (suc M (area M r (m*p)))→
    (M.bit j W ↔ j=area M r (m*p) ∨ ∃ i,M.le i r ∧ ∃ a<m,∃ b<p,
      j=M.add (index M i (m*p) a) (M.mul (nv M m) (nv M b)) ∧
        M.bit (index M i m a) Z ∧ M.bit (index M i p b) V)

theorem combine_semantics (m p : Nat) (n : NEnv M) (s : SEnv M) :
    Eval M n s (combineSpec m p) ↔ CombineSem M m p (n 0) (s 1) (s 3) (s 4) := by
  simp only [combineSpec,combineBit,CombineSem,index,area,suc,nv,Eval,evalTerm,push,
    all,existsN,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    imp,iff,add,mul,one,succ,numeral,addr,evalNatTerm_generic]
  constructor
  · rintro ⟨h,H⟩
    refine ⟨h,?_⟩
    intro j hj
    constructor
    · intro hb
      rcases (H j hj.1 hj).1 hb with he|⟨i,hi,a,ha,b,hb,hha,hhb,he,hz,hv⟩
      · exact Or.inl he
      · obtain ⟨A,hA,heA⟩ := numeral_strict_exhaust F a m hha
        obtain ⟨B,hB,heB⟩ := numeral_strict_exhaust F b p hhb
        subst a; subst b
        exact Or.inr ⟨i,hi,A,hA,B,hB,he,hz,hv⟩
    · intro hb
      apply (H j hj.1 hj).2
      rcases hb with he|⟨i,hi,a,ha,b,hb,he,hz,hv⟩
      · exact Or.inl he
      · have hha := (numeral_lt F a m).mpr ha
        have hhb := (numeral_lt F b p).mpr hb
        exact Or.inr ⟨i,hi,nv M a,hha.1,nv M b,hhb.1,hha,hhb,he,hz,hv⟩
  · rintro ⟨h,H⟩
    refine ⟨h,?_⟩
    intro j _ hj
    constructor
    · intro hb
      rcases (H j hj).mp hb with he|⟨i,hi,a,ha,b,hb,he,hz,hv⟩
      · exact Or.inl he
      · have hha := (numeral_lt F a m).mpr ha
        have hhb := (numeral_lt F b p).mpr hb
        exact Or.inr ⟨i,hi,nv M a,hha.1,nv M b,hhb.1,hha,hhb,he,hz,hv⟩
    · intro hb
      apply (H j hj).mpr
      rcases hb with he|⟨i,hi,a,ha,b,hb,hha,hhb,he,hz,hv⟩
      · exact Or.inl he
      · obtain ⟨A,hA,heA⟩ := numeral_strict_exhaust F a m hha
        obtain ⟨B,hB,heB⟩ := numeral_strict_exhaust F b p hhb
        subst a; subst b
        exact Or.inr ⟨i,hi,A,hA,B,hB,he,hz,hv⟩

section Local
variable (HV : Satisfies M V0.Axiom) (s : SEnv M)
include HV s

theorem combine_index (i : M.Num) (m p a b : Nat) :
    M.add (index M i (m*p) a) (M.mul (nv M m) (nv M b))=index M i (m*p) (a+m*b) := by
  unfold index
  rw [nv_mul F,add_assoc F HV s,nv_add F]

theorem combined_row (m p : Nat) (r : M.Num) (Z V W : M.Str)
    (hW : CombineSem M m p r Z V W) (i : M.Num) (hi : M.le i r) (z : Nat) (hz : z<m*p) :
    M.bit (index M i (m*p) z) W ↔ ∃ a<m,∃ b<p,z=a+m*b ∧
      M.bit (index M i m a) Z ∧ M.bit (index M i p b) V := by
  have hlt := rect_inside F HV s i r (nv M z) (m*p) hi (nv_strict F _ _ hz)
  have hstrict : strict M (index M i (m*p) z) (suc M (area M r (m*p))) := (F.B11 _ _).mp hlt.1
  rw [hW.2 _ hstrict]
  constructor
  · rintro (he|⟨j,hj,a,ha,b,hb,he,hza,hvb⟩)
    · exact False.elim (hlt.2 he)
    · rw [combine_index F HV s] at he
      have hbd := ATGPaperIIITrace.combined_bound ha hb
      obtain ⟨hij,hvz⟩ := rect_unique F HV s i j (nv M z) (nv M (a+m*b)) (m*p)
        (nv_strict F _ _ hz) (nv_strict F _ _ hbd) he
      subst j
      exact ⟨a,ha,b,hb,(numeral_eq F _ _).mp hvz,hza,hvb⟩
  · rintro ⟨a,ha,b,hb,he,hza,hvb⟩
    exact Or.inr ⟨i,hi,a,ha,b,hb,by rw [he,combine_index F HV s],hza,hvb⟩

omit HV s in
theorem length_marker (a : M.Num) (W : M.Str)
    (hl : M.le (M.length W) (suc M a)) (hbit : M.bit a W) :
    M.length W=suc M a := by
  rcases (le_suc_split F _ _).mp hl with h|he
  · have h' := F.L1 _ _ hbit
    exact False.elim (h'.2 (F.B7 _ _ h'.1 h))
  · exact he

theorem combine_sem_correct (m p : Nat) (hm : 0<m) (hp : 0<p) (r : M.Num) (X Z C V W : M.Str)
    (hZ : ModSem M m r X Z) (hC : CarrySem M m r X Z C)
    (hV : ModSem M p r C V) (hW : CombineSem M m p r Z V W) :
    ModSem M (m*p) r X W := by
  have hmk : M.bit (area M r (m*p)) W :=
    (hW.2 _ ((F.B11 _ _).mp (le_refl F _))).mpr (Or.inl rfl)
  have hLen := length_marker F _ W hW.1 hmk
  have hz0 : 0<m*p := Nat.mul_pos hm hp
  refine ⟨hLen,hmk,?_,?_,?_⟩
  · apply (combined_row F HV s _ _ _ _ _ _ hW M.zero (F.B9 r) 0 hz0).mpr
    exact ⟨0,hm,0,hp,by simp,hZ.2.2.1,hV.2.2.1⟩
  · intro i hi
    obtain ⟨a,ha,hA⟩ := hZ.2.2.2.1 i hi
    obtain ⟨b,hb,hB⟩ := hV.2.2.2.1 i hi
    refine ⟨a+m*b,ATGPaperIIITrace.combined_bound ha hb,?_⟩
    intro z hz
    rw [combined_row F HV s _ _ _ _ _ _ hW i hi z hz]
    constructor
    · rintro ⟨a',ha',b',hb',he,hza,hvb⟩
      have hea := (hA a' ha').mp hza
      have heb := (hB b' hb').mp hvb
      rw [← hea,← heb] at he
      exact he.symm
    · intro he
      exact ⟨a,ha,b,hb,he.symm,(hA a ha).mpr rfl,(hB b hb).mpr rfl⟩
  · intro i hi a ha b hb h1 h2
    have his := suc_le_of_strict F i r hi
    obtain ⟨a0,ha0,b0,hb0,he0,hl0,hh0⟩ :=
      (combined_row F HV s _ _ _ _ _ _ hW i hi.1 a ha).mp h1
    obtain ⟨a1,ha1,b1,hb1,he1,hl1,hh1⟩ :=
      (combined_row F HV s _ _ _ _ _ _ hW (suc M i) his b hb).mp h2
    have hlow := hZ.2.2.2.2 i hi a0 ha0 a1 ha1 hl0 hl1
    have hhigh := hV.2.2.2.2 i hi b0 hb0 b1 hb1 hh0 hh1
    have hall := hZ.2.2.2.1 i hi.1
    obtain ⟨a',ha',hA⟩ := hall
    have haeq := (hA a0 ha0).mp hl0
    have hc : M.bit i C ↔ M.bit i X ∧ a0=m-1 := by
      rw [hC.2 i ((F.B11 i r).mp hi.1)]
      have hlast := hA (m-1) (by omega)
      rw [haeq] at hlast
      rw [hlast]
      constructor
      · rintro (he|⟨_,hx,ha'⟩)
        · exact False.elim (hi.2 he)
        · exact ⟨hx,ha'⟩
      · rintro ⟨hx,ha'⟩; exact Or.inr ⟨hi,hx,ha'⟩
    refine ⟨?_,?_⟩
    · intro hx
      have hl := hlow.1 hx
      have ht := ATGPaperIIITrace.combine_step (h:=b0) hm hp ha0 true
      simp only [ATGPaperIIITrace.bitNat] at ht
      by_cases he : a0=m-1
      · have hCarry : M.bit i C := hc.mpr ⟨hx,he⟩
        have hh := hhigh.1 hCarry
        have htest : m≤a0+1 := by omega
        simp [htest] at ht
        rw [he0,he1,hl,hh]
        exact ht.symm
      · have hCarry : ¬M.bit i C := fun h=>(he ((hc.mp h).2))
        have hh := hhigh.2 hCarry
        have htest : ¬m≤a0+1 := by omega
        simp [htest,Nat.mod_eq_of_lt hb0] at ht
        rw [he0,he1,hl,hh]
        exact ht.symm
    · intro hx
      have hl := hlow.2 hx
      have hh := hhigh.2 (fun h=>hx (hc.mp h).1)
      rw [he0,he1,hl,hh]

theorem composition_bare (m p : Nat) (hm : 0<m) (hp : 0<p) (n : NEnv M) :
    Eval M n s (compositionMatrix m p) := by
  simp only [compositionMatrix,Eval]
  rintro ⟨hZ,hC,hV,hW⟩
  have hZm := (mod_semantics F m hm n (fun i=>if i=0 then s 0 else s 1)).mp
    ((modAt_general M m 0 1 n s).mp hZ)
  have hVm := (mod_semantics F p hp n (fun i=>if i=0 then s 2 else s 3)).mp
    ((modAt_general M p 2 3 n s).mp hV)
  have HC := (carry_semantics m n s).mp hC
  have HW := (combine_semantics F m p n s).mp hW
  exact (modAt_general M (m*p) 0 4 n s).mpr
    ((mod_semantics F (m*p) (Nat.mul_pos hm hp) n (fun i=>if i=0 then s 0 else s 4)).mpr
      (combine_sem_correct F HV s m p hm hp (n 0) (s 0) (s 1) (s 2) (s 3) (s 4) hZm HC hVm HW))

def ProjSem (M : Model) (m d : Nat) (r : M.Num) (Z W : M.Str) : Prop :=
  M.le (M.length W) (suc M (area M r d)) ∧
  ∀ j,strict M j (suc M (area M r d))→
    (M.bit j W ↔ j=area M r d ∨ ∃ i,M.le i r ∧ ∃ a<m,∃ z<d,
      j=index M i d z ∧ M.bit (index M i m a) Z ∧ ∃ k≤m,a=k*d+z)

omit HV s in
theorem proj_semantics (m d : Nat) (n : NEnv M) (s : SEnv M) :
    Eval M n s (projSpec m d) ↔ ProjSem M m d (n 0) (s 1) (s 2) := by
  simp only [projSpec,projBit,ProjSem,index,area,suc,nv,Eval,evalTerm,push,
    all,existsN,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    imp,iff,add,mul,one,succ,numeral,addr,evalNatTerm_generic]
  constructor
  · rintro ⟨h,H⟩
    refine ⟨h,?_⟩
    intro j hj
    constructor
    · intro hb
      rcases (H j hj.1 hj).1 hb with he|⟨i,hi,a,ha,z,hz,hha,hhz,he,hza,k,hk,hak⟩
      · exact Or.inl he
      · obtain ⟨A,hA,heA⟩ := numeral_strict_exhaust F a m hha
        obtain ⟨B,hB,heB⟩ := numeral_strict_exhaust F z d hhz
        obtain ⟨K,hK,heK⟩ := numeral_exhaust F k m hk
        rw [heA,heB,heK] at hak
        change nv M A=M.add (M.mul (nv M K) (nv M d)) (nv M B) at hak
        rw [nv_mul F,nv_add F] at hak
        exact Or.inr ⟨i,hi,A,hA,B,hB,by simpa [heB] using he,by simpa [heA] using hza,K,hK,(numeral_eq F _ _).mp hak⟩
    · intro hb
      apply (H j hj.1 hj).2
      rcases hb with he|⟨i,hi,a,ha,z,hz,he,hza,k,hk,hak⟩
      · exact Or.inl he
      · have hha := (numeral_lt F a m).mpr ha
        have hhz := (numeral_lt F z d).mpr hz
        have hK := (numeral_le F k m).mpr hk
        refine Or.inr ⟨i,hi,nv M a,hha.1,nv M z,hhz.1,hha,hhz,he,hza,nv M k,hK,?_⟩
        change nv M a=M.add (M.mul (nv M k) (nv M d)) (nv M z)
        rw [nv_mul F,nv_add F,hak]
  · rintro ⟨h,H⟩
    refine ⟨h,?_⟩
    intro j _ hj
    constructor
    · intro hb
      rcases (H j hj).mp hb with he|⟨i,hi,a,ha,z,hz,he,hza,k,hk,hak⟩
      · exact Or.inl he
      · have hha := (numeral_lt F a m).mpr ha
        have hhz := (numeral_lt F z d).mpr hz
        have hK := (numeral_le F k m).mpr hk
        refine Or.inr ⟨i,hi,nv M a,hha.1,nv M z,hhz.1,hha,hhz,he,hza,nv M k,hK,?_⟩
        change nv M a=M.add (M.mul (nv M k) (nv M d)) (nv M z)
        rw [nv_mul F,nv_add F,hak]
    · intro hb
      apply (H j hj).mpr
      rcases hb with he|⟨i,hi,a,ha,z,hz,hha,hhz,he,hza,k,hk,hak⟩
      · exact Or.inl he
      · obtain ⟨A,hA,heA⟩ := numeral_strict_exhaust F a m hha
        obtain ⟨B,hB,heB⟩ := numeral_strict_exhaust F z d hhz
        obtain ⟨K,hK,heK⟩ := numeral_exhaust F k m hk
        rw [heA,heB,heK] at hak
        change nv M A=M.add (M.mul (nv M K) (nv M d)) (nv M B) at hak
        rw [nv_mul F,nv_add F] at hak
        exact Or.inr ⟨i,hi,A,hA,B,hB,by simpa [heB] using he,by simpa [heA] using hza,K,hK,(numeral_eq F _ _).mp hak⟩

theorem projected_row (m d : Nat) (r : M.Num) (Z W : M.Str) (hW : ProjSem M m d r Z W)
    (i : M.Num) (hi : M.le i r) (z : Nat) (hz : z<d) :
    M.bit (index M i d z) W ↔ ∃ a<m,M.bit (index M i m a) Z ∧ a%d=z := by
  have hlt := rect_inside F HV s i r (nv M z) d hi (nv_strict F _ _ hz)
  have hstrict : strict M (index M i d z) (suc M (area M r d)) := (F.B11 _ _).mp hlt.1
  rw [hW.2 _ hstrict]
  constructor
  · rintro (he|⟨j,hj,a,ha,z',hz',he,hza,k,hk,hak⟩)
    · exact False.elim (hlt.2 he)
    · obtain ⟨hij,hvz⟩ := rect_unique F HV s i j (nv M z) (nv M z') d
        (nv_strict F _ _ hz) (nv_strict F _ _ hz') he
      subst j
      have hzj := (numeral_eq F z z').mp hvz
      subst z'
      refine ⟨a,ha,hza,?_⟩
      rw [hak,Nat.mul_comm k d,Nat.mul_add_mod,Nat.mod_eq_of_lt hz]
  · rintro ⟨a,ha,hza,he⟩
    let k := a/d
    have hk : k≤m := Nat.le_trans (Nat.div_le_self _ _) (by omega)
    have hq := Nat.mod_add_div a d
    rw [he] at hq
    have hq' : a=k*d+z := by dsimp [k]; rw [Nat.mul_comm]; omega
    exact Or.inr ⟨i,hi,a,ha,z,hz,rfl,hza,k,hk,hq'⟩

theorem projection_sem_correct (m d : Nat) (hm : 0<m) (hd : 0<d) (hdvd : d∣m) (r : M.Num) (X Z W : M.Str)
    (hZ : ModSem M m r X Z) (hW : ProjSem M m d r Z W) :
    ModSem M d r X W := by
  have hmk : M.bit (area M r d) W :=
    (hW.2 _ ((F.B11 _ _).mp (le_refl F _))).mpr (Or.inl rfl)
  refine ⟨length_marker F _ W hW.1 hmk,hmk,?_,?_,?_⟩
  · exact (projected_row F HV s m d r Z W hW M.zero (F.B9 _) 0 hd).mpr ⟨0,hm,hZ.2.2.1,Nat.zero_mod _⟩
  · intro i hi
    obtain ⟨a,ha,hA⟩ := hZ.2.2.2.1 i hi
    refine ⟨a%d,Nat.mod_lt _ hd,?_⟩
    intro z hz
    rw [projected_row F HV s _ _ _ _ _ hW i hi z hz]
    constructor
    · rintro ⟨b,hb,hbit,he⟩
      rw [(hA b hb).mp hbit]
      exact he
    · intro he
      exact ⟨a,ha,(hA a ha).mpr rfl,he⟩
  · intro i hi a ha b hb h1 h2
    obtain ⟨a0,ha0,hza,heA⟩ := (projected_row F HV s _ _ _ _ _ hW i hi.1 a ha).mp h1
    obtain ⟨b0,hb0,hzb,heB⟩ := (projected_row F HV s _ _ _ _ _ hW (suc M i) (suc_le_of_strict F _ _ hi) b hb).mp h2
    have H := hZ.2.2.2.2 i hi a0 ha0 b0 hb0 hza hzb
    refine ⟨?_,?_⟩
    · intro hx
      rw [← heA,← heB,H.1 hx,Nat.mod_mod_of_dvd _ hdvd,Nat.mod_add_mod]
    · intro hx
      rw [← heA,← heB,H.2 hx]

theorem projection_bare (m d : Nat) (hm : 0<m) (hd : 0<d) (hdvd : d∣m) (n : NEnv M) :
    Eval M n s (projMatrix m d) := by
  simp only [projMatrix,Eval]
  rintro ⟨hZ,hW⟩
  have hZm := (mod_semantics F m hm n (fun i=>if i=0 then s 0 else s 1)).mp
    ((modAt_general M m 0 1 n s).mp hZ)
  exact (modAt_general M d 0 2 n s).mpr
    ((mod_semantics F d hd n (fun i=>if i=0 then s 0 else s 2)).mpr
      (projection_sem_correct F HV s m d hm hd hdvd (n 0) (s 0) (s 1) (s 2) hZm ((proj_semantics F m d n s).mp hW)))
end Local

/- The local bounded correctness matrices themselves follow in every model
    of the actual bare V0 axiom set. The previous universal-true base is not
    used. -/
omit F in
theorem composition_V0 (M : Model) (HV : Satisfies M V0.Axiom) (m p : Nat)
    (hm : 0<m) (hp : 0<p) (n : NEnv M) (s : SEnv M) :
    Eval M n s (compositionMatrix m p) :=
  composition_bare (basic_facts M HV s) HV s m p hm hp n

omit F in
theorem projection_V0 (M : Model) (HV : Satisfies M V0.Axiom) (m d : Nat)
    (hm : 0<m) (hd : 0<d) (hdvd : d∣m) (n : NEnv M) (s : SEnv M) :
    Eval M n s (projMatrix m d) :=
  projection_bare (basic_facts M HV s) HV s m d hm hd hdvd n

omit F in
theorem compose_guarded_V0 (M : Model) (G : NEnv M→Prop) (m p : Nat) (hm : 0<m) (hp : 0<p)
    (HV : Satisfies M V0.Axiom)
    (H1 : GuardedMod M G m) (H2 : GuardedMod M G p) :
    GuardedMod M G (m*p) := by
  intro n hn s
  let X := s 0
  obtain ⟨Z,hZ⟩ := H1 n hn (fun _=>X)
  have hZ' := (modAt_general M m 1 0 n (push Z (fun _=>X))).mp hZ
  obtain ⟨C,hC⟩ := carry_build M HV m n X Z
  obtain ⟨V,hV⟩ := H2 n hn (fun _=>C)
  have hV' := (modAt_general M p 1 0 n (push V (fun _=>C))).mp hV
  obtain ⟨W,hW⟩ := combine_build M HV m p n X Z C V
  have h := composition_V0 M HV m p hm hp n (env5 X Z C V W)
  have eZ : Eval M n (env5 X Z C V W) (modAt m 0 1) :=
    (modAt_general M m 0 1 n _).mpr hZ'
  have eV : Eval M n (env5 X Z C V W) (modAt p 2 3) :=
    (modAt_general M p 2 3 n _).mpr hV'
  change _ → Eval M n (env5 X Z C V W) (modAt (m*p) 0 4) at h
  have hR := h ⟨eZ,hC V W,eV,hW⟩
  refine ⟨W,?_⟩
  exact (modAt_general M (m*p) 1 0 n (push W s)).mpr
    ((modAt_general M (m*p) 0 4 n (env5 X Z C V W)).mp hR)

omit F in
theorem projection_guarded_V0 (M : Model) (G : NEnv M→Prop) (m d : Nat) (hm : 0<m) (hd : 0<d) (hdvd : d∣m)
    (HV : Satisfies M V0.Axiom)
    (H1 : GuardedMod M G m) : GuardedMod M G d := by
  intro n hn s
  let X := s 0
  obtain ⟨Z,hZ⟩ := H1 n hn (fun _=>X)
  have hZ' := (modAt_general M m 1 0 n (push Z (fun _=>X))).mp hZ
  obtain ⟨W,hW⟩ := proj_build M HV m d n X Z
  have h := projection_V0 M HV m d hm hd hdvd n (env5 X Z W X X)
  have eZ : Eval M n (env5 X Z W X X) (modAt m 0 1) :=
    (modAt_general M m 0 1 n _).mpr hZ'
  change _→Eval M n (env5 X Z W X X) (modAt d 0 2) at h
  have hR := h ⟨eZ,hW⟩
  refine ⟨W,?_⟩
  exact (modAt_general M d 1 0 n (push W s)).mpr
    ((modAt_general M d 0 2 n (env5 X Z W X X)).mp hR)

omit F in
theorem product_guarded_iff_V0 (M : Model) (G : NEnv M→Prop) (m p : Nat) (hm : 0<m) (hp : 0<p)
    (HV : Satisfies M V0.Axiom) :
    GuardedMod M G (m*p) ↔ GuardedMod M G m ∧ GuardedMod M G p := by
  constructor
  · intro h
    exact ⟨projection_guarded_V0 M G _ _ (Nat.mul_pos hm hp) hm (Nat.dvd_mul_right m p) HV h,
      projection_guarded_V0 M G _ _ (Nat.mul_pos hm hp) hp (Nat.dvd_mul_left p m) HV h⟩
  · rintro ⟨h1,h2⟩
    exact compose_guarded_V0 M G m p hm hp HV h1 h2

omit F in
theorem primePower_guarded_iff_V0 (M : Model) (G : NEnv M→Prop) (p e : Nat) (hp : 0<p)
    (HV : Satisfies M V0.Axiom) :
    GuardedMod M G (p^(e+1)) ↔ GuardedMod M G p := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.pow_succ p (e+1),product_guarded_iff_V0 M G _ _ (Nat.pow_pos hp) hp HV,ih]
    simp

end ATGPaperIIIV0Mod
#print axioms ATGPaperIIIV0Mod.numeral_eq
#print axioms ATGPaperIIIV0Mod.numeral_le
#print axioms ATGPaperIIIV0Mod.numeral_lt
#print axioms ATGPaperIIIV0Mod.mod_semantics
#print axioms ATGPaperIIIV0Mod.carry_semantics
#print axioms ATGPaperIIIV0Mod.combine_semantics
#print axioms ATGPaperIIIV0Mod.combine_index
#print axioms ATGPaperIIIV0Mod.combined_row
#print axioms ATGPaperIIIV0Mod.length_marker
#print axioms ATGPaperIIIV0Mod.combine_sem_correct
#print axioms ATGPaperIIIV0Mod.composition_bare
#print axioms ATGPaperIIIV0Mod.proj_semantics
#print axioms ATGPaperIIIV0Mod.projected_row
#print axioms ATGPaperIIIV0Mod.projection_sem_correct
#print axioms ATGPaperIIIV0Mod.projection_bare
#print axioms ATGPaperIIIV0Mod.composition_V0
#print axioms ATGPaperIIIV0Mod.projection_V0
#print axioms ATGPaperIIIV0Mod.compose_guarded_V0
#print axioms ATGPaperIIIV0Mod.projection_guarded_V0
#print axioms ATGPaperIIIV0Mod.product_guarded_iff_V0
#print axioms ATGPaperIIIV0Mod.primePower_guarded_iff_V0
