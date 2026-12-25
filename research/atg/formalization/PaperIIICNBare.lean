import PaperIIICNExponent

namespace ATGPaperIIICNBare
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent

def DvdM (M : Model) (a b : M.Num) : Prop :=
  ∃ q,M.le q b ∧ M.mul a q=b
def Pow2M (M : Model) (x : M.Num) : Prop :=
  strict M M.zero x ∧ ∀ y,M.le y x→(strict M M.one y ∧ DvdM M y x)→DvdM M (nv M 2) y
def QRM (M : Model) (x y q r : M.Num) : Prop :=
  x=M.add (M.mul y q) r ∧ strict M r y
def RemM (M : Model) (x y r : M.Num) : Prop := ∃ q,M.le q x ∧ QRM M x y q r
def Pow4M (M : Model) (x : M.Num) : Prop := Pow2M M x ∧ RemM M x (nv M 3) M.one
def LenBitM (M : Model) (u x : M.Num) : Prop :=
  ((u=M.zero) ∧ M.zero=M.one ∧ M.zero=M.zero) ∨
  ∃ q,M.le q x ∧ ∃ r,M.le r u ∧ QRM M x u q r ∧ RemM M q (nv M 2) M.one
def SqrtM (M : Model) (x y : M.Num) : Prop :=
  M.le (M.mul y y) x ∧ strict M x (M.mul (suc M y) (suc M y))
def MaskM (M : Model) (m : M.Num) : Prop :=
  ¬LenBitM M M.one m ∧ LenBitM M (nv M 2) m ∧
  ∀ t,M.le t m→(Pow2M M t ∧ strict M (nv M 2) t)→
    (LenBitM M t m ↔ Pow4M M t ∧ ∃ u,M.le u t ∧ SqrtM M t u ∧ LenBitM M u m)
def PPow2M (M : Model) (u : M.Num) : Prop :=
  Pow2M M u ∧ ∃ m,M.le m (M.add u u) ∧ strict M m (M.add u u) ∧ MaskM M m ∧ LenBitM M u m
def ExtM (M : Model) (u z v : M.Num) : Prop :=
  ∃ q,M.le q z ∧ ∃ r,M.le r u ∧ QRM M z u q r ∧ RemM M q u v

def StepM (M : Model) (u a b : M.Num) : Prop :=
  ∃ a0,M.le a0 u ∧ ∃ b0,M.le b0 u ∧ ∃ a1,M.le a1 (M.mul u u) ∧
  ∃ b1,M.le b1 (M.mul u u) ∧ ExtM M u a a0 ∧ ExtM M u b b0 ∧
    ExtM M (M.mul u u) a a1 ∧ ExtM M (M.mul u u) b b1 ∧
      ((a1=M.add a0 a0 ∧ b1=M.mul b0 b0) ∨
       (a1=suc M (M.add a0 a0) ∧ b1=M.add (M.mul b0 b0) (M.mul b0 b0)))

def PositiveM (M : Model) (x y a b : M.Num) : Prop :=
  strict M M.zero x ∧ strict M M.one y ∧ ExtM M (nv M 4) a M.one ∧
    ExtM M (nv M 4) b (nv M 2) ∧
      (∀ u,M.le u y→(M.le (nv M 4) u ∧ PPow2M M u)→StepM M u a b) ∧
      ∃ u,M.le u (M.mul y y) ∧ PPow2M M u ∧ ExtM M u a x ∧ ExtM M u b y

def fourth (M : Model) (y : M.Num) : M.Num := M.mul (M.mul y y) (M.mul y y)

def ExpM (M : Model) (x y : M.Num) : Prop :=
  (x=M.zero ∧ y=M.one) ∨
  ∃ a,M.le a (fourth M y) ∧ ∃ b,M.le b (fourth M y) ∧
    strict M a (fourth M y) ∧ strict M b (fourth M y) ∧ PositiveM M x y a b

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
theorem cnExp_eval_model (M : Model) (x y : M.Num) (s : SEnv M) :
    Rel M cnExp s x y ↔ ExpM M x y := by
  simp [Rel,cnExp,ExpM,expPositive,PositiveM,stepRel,StepM,ext,ExtM,ppow2,PPow2M,
    mask,MaskM,sqrtRel,SqrtM,lenBit,LenBitM,pow4,Pow4M,rem,RemM,qr,QRM,pow2,Pow2M,
    divides,DvdM,sq,dbl,fourth,all,existsN,free,eq,le,lt,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,imp,iff,add,mul,zero,one,succ,numeral,Eval,evalTerm,push,pairEnv,
    evalNatTerm_generic,nv,suc,strict,iff_iff_implies_and_implies]

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

omit F HV s in
theorem cn_zero (M : Model) (s : SEnv M) : Rel M cnExp s M.zero M.one :=
  (cnExp_eval_model M _ _ s).mpr (Or.inl ⟨rfl,rfl⟩)

theorem cn_positive (i v : M.Num) (H : Rel M cnExp s i v) : strict M M.zero v := by
  rcases (cnExp_eval_model M i v s).mp H with ⟨_,rfl⟩|⟨a,_,b,_,_,_,_,hv,_⟩
  · refine ⟨F.B9 _,?_⟩
    intro he
    exact F.B1 M.zero (by unfold suc; rw [zero_add F HV s,he])
  · exact le_strict_trans F HV s _ _ _ (F.B9 _) hv

omit F HV s in
theorem cn_zero_exact (v : M.Num) : ExpM M M.zero v ↔ v=M.one := by
  constructor
  · rintro (⟨_,hv⟩|⟨a,_,b,_,_,_,hx,_⟩)
    · exact hv
    · exact False.elim (hx.2 rfl)
  · intro h; exact Or.inl ⟨rfl,h⟩

omit F HV s in
theorem cn_one_exact (i : M.Num) : ExpM M i M.one ↔ i=M.zero := by
  constructor
  · rintro (⟨hi,_⟩|⟨a,_,b,_,_,_,_,hy,_⟩)
    · exact hi
    · exact False.elim (hy.2 rfl)
  · intro h; exact Or.inl ⟨h,rfl⟩

theorem divmod_total (x y : M.Num) (hy : strict M M.zero y) :
    ∃ q,M.le q x ∧ ∃ r,M.le r y ∧ QRM M x y q r := by
  let p := (existsN (free 0) fun q=>existsN (free 1) fun r=>qr (free 0) (free 1) q r) 0
  let n : NEnv M := fun _=>y
  have he (a : M.Num) : Eval M (push a n) s p ↔
      ∃ q,M.le q a ∧ ∃ r,M.le r y ∧ QRM M a y q r := by
    simp [p,qr,existsN,free,eq,lt,PaperI.NativeFormula.and,add,mul,Eval,evalTerm,push,n,QRM,strict]
  apply (he x).mp
  apply induction_at F HV p n s
  · apply (he M.zero).mpr
    refine ⟨M.zero,le_refl F _,M.zero,F.B9 _,?_,hy⟩
    rw [F.B5,F.B3]
  · intro a IH
    obtain ⟨q,hq,r,hr,ha,hrs⟩ := (he a).mp IH
    apply (he (suc M a)).mpr
    have hnext := suc_le_of_strict F _ _ hrs
    by_cases h : suc M r=y
    · refine ⟨suc M q,suc_le_suc F _ _ hq,M.zero,F.B9 _,?_,hy⟩
      rw [F.B3,F.B6,ha,← F.B4,h]
    · refine ⟨q,le_suc F _ _ hq,suc M r,hnext,?_,⟨hnext,h⟩⟩
      rw [F.B4,← ha]

theorem qr_unique (x y q r q' r' : M.Num) (H : QRM M x y q r)
    (K : QRM M x y q' r') : q=q' ∧ r=r' := by
  have h : M.add (M.mul y q) r=M.add (M.mul y q') r' := H.1.symm.trans K.1
  rw [mul_comm F HV s y q,mul_comm F HV s y q'] at h
  exact rect_unique_general F HV s q q' r r' y H.2 K.2 h

theorem rem_total (x y : M.Num) (hy : strict M M.zero y) : ∃ r,RemM M x y r := by
  obtain ⟨q,hq,r,hr,H⟩ := divmod_total F HV s x y hy
  exact ⟨r,q,hq,H⟩

theorem rem_unique (x y r r' : M.Num) (H : RemM M x y r) (K : RemM M x y r') : r=r' := by
  obtain ⟨q,_,h⟩ := H
  obtain ⟨q',_,k⟩ := K
  exact (qr_unique F HV s x y q r q' r' h k).2

theorem ext_total (u z : M.Num) (hu : strict M M.zero u) : ∃ v,ExtM M u z v := by
  obtain ⟨q,hq,r,hr,H⟩ := divmod_total F HV s z u hu
  obtain ⟨v,hv⟩ := rem_total F HV s q u hu
  exact ⟨v,q,hq,r,hr,H,hv⟩

theorem ext_unique (u z v w : M.Num) (H : ExtM M u z v) (K : ExtM M u z w) : v=w := by
  obtain ⟨q,_,r,_,h,hv⟩ := H
  obtain ⟨q',_,r',_,k,hw⟩ := K
  obtain ⟨he,_⟩ := qr_unique F HV s z u q r q' r' h k
  subst q'
  exact rem_unique F HV s q u v w hv hw

omit F HV s in
theorem ext_lt (M : Model) (u z v : M.Num) (H : ExtM M u z v) : strict M v u := by
  obtain ⟨q,_,r,_,_,t,_,ht⟩ := H
  exact ht.2

end ATGPaperIIICNBare
#print axioms ATGPaperIIICNBare.cnExp_eval_model
#print axioms ATGPaperIIICNBare.cn_zero
#print axioms ATGPaperIIICNBare.cn_positive
#print axioms ATGPaperIIICNBare.cn_zero_exact
#print axioms ATGPaperIIICNBare.cn_one_exact
#print axioms ATGPaperIIICNBare.divmod_total
#print axioms ATGPaperIIICNBare.qr_unique
#print axioms ATGPaperIIICNBare.rem_total
#print axioms ATGPaperIIICNBare.rem_unique
#print axioms ATGPaperIIICNBare.ext_total
#print axioms ATGPaperIIICNBare.ext_unique
#print axioms ATGPaperIIICNBare.ext_lt
