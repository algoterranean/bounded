import TV0ActualMCVP

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIIModSyntax PaperI.NativeFormula
noncomputable section

def rowFormula (m : Nat) : Formula :=
  (existsN (numeral m) fun a=>and (lt a (numeral m))
    (all (numeral m) fun x=>imp (lt x (numeral m))
      (iff (bit (pairE (free 0) x) 0) (eq a x)))) 0

def RowOne (M : Model) (m : Nat) (Y : M.Str) (i : M.Num) : Prop :=
  ∃ a<m,∀ x<m,M.bit (pairM M i (nv M x)) Y ↔ a=x

variable {M : Model} (F : BasicFacts M) (H : Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem rowFormula_sem (m : Nat) (Y : M.Str) (i : M.Num) (n : NEnv M) :
    Eval M (push i n) (fun _=>Y) (rowFormula m) ↔ RowOne M m Y i := by
  simp only [rowFormula,RowOne,existsN,PaperI.NativeFormula.and,lt,all,imp,iff,bit,eq,
    pairE,Eval,evalTerm,pairT_model,push,numeral,free,evalNatTerm_generic]
  constructor
  · rintro ⟨a,_,ha,hrow⟩
    obtain ⟨A,hA,rfl⟩ := numeral_strict_exhaust F a m ha
    refine ⟨A,hA,?_⟩
    intro x hx
    have hx' := (numeral_lt F x m).mpr hx
    exact ⟨fun h=>(numeral_eq F _ _).mp ((hrow _ hx'.1 hx').1 h),
      fun h=>(hrow _ hx'.1 hx').2 ((numeral_eq F _ _).mpr h)⟩
  · rintro ⟨a,ha,hrow⟩
    have ha' := (numeral_lt F a m).mpr ha
    refine ⟨nv M a,ha'.1,ha',?_⟩
    intro x _ hx
    obtain ⟨X,hX,rfl⟩ := numeral_strict_exhaust F x m hx
    exact ⟨fun h=>(numeral_eq F _ _).mpr ((hrow X hX).mp h),
      fun h=>(hrow X hX).mpr ((numeral_eq F _ _).mp h)⟩

theorem actual_modCircuit (m : Nat) (hm : 0<m) (r : M.Num) (X : M.Str)
    (hTV : Satisfies M TV0Axiom) :
    ∃ Y : M.Str, (∀ x<m,M.bit (pairM M M.zero (nv M x)) Y ↔ x=0) ∧
      (∀ z,M.le z r→∀ x<m,
        M.bit (pairM M (suc M z) (nv M x)) Y ↔
        ∃ u<m,M.bit (pairM M z (nv M u)) Y ∧
          (M.bit z X→x=(u+1)%m) ∧ (¬M.bit z X→x=u)) := by
  obtain ⟨Eword,hE⟩ := modEdge_build F H s m r X
  obtain ⟨G,hGlen,_⟩ := comprehension_of_satisfies M H .falsum
    (fun _=>M.zero) s M.zero
  have hG (j : M.Num) : ¬M.bit j G := by
    intro hh
    have hl := F.L1 j G hh
    have he := le_trans F H s _ _ _ hl.1 hGlen
    have hz := F.B7 _ _ he (F.B9 _)
    subst j
    exact hl.2 (F.B7 _ _ (F.B9 _) hGlen)
  obtain ⟨I,hIlen,hIbits⟩ := comprehension_of_satisfies M H (.eq (.var 0) .zero)
    (fun _=>M.zero) s M.one
  have hI (x : Nat) : M.bit (nv M x) I ↔ x=0 := by
    constructor
    · intro h
      have hl := strict_le_trans F H s _ _ _ (F.L1 _ _ h) hIlen
      have hl' : strict M (nv M x) (nv M 1) := by
        have hone : nv M 1=M.one := by change M.add M.zero M.one=M.one; exact zero_add F H s _
        rwa [hone]
      have hh := (numeral_lt F x 1).mp hl'
      omega
    · intro h; subst x
      have hp : strict M M.zero M.one := by
        have hone : nv M 1=M.one := by change M.add M.zero M.one=M.one; exact zero_add F H s _
        rw [←hone]
        exact nv_strict F 0 1 (by decide)
      exact (hIbits _ hp).mpr rfl
  let n := pairEnv (nv M m) (suc M r)
  let ss := fun j=>if j=0 then Eword else if j=1 then G else I
  obtain ⟨Y,hY⟩ := hTV MCVP (Or.inr rfl) n ss
  have hv := (mcvpView_exact M n (push Y ss)).mp hY
  change MCVPView M (nv M m) (suc M r) Eword G I Y at hv
  refine ⟨Y,?_,?_⟩
  · intro x hx
    have h0 : strict M M.zero (suc M r) := (F.B11 _ _).mp (F.B9 _)
    exact ((hv _ ((numeral_lt F x m).mpr hx) _ h0).1).trans (hI x)
  · intro z hz x hx
    have hstep := (hv _ ((numeral_lt F x m).mpr hx) z ((F.B11 _ _).mp hz)).2
    rw [hstep]
    constructor
    · rintro (ha|ho)
      · exact False.elim (hG _ ha.1)
      · obtain ⟨u,hu,he,hy⟩ := ho.2
        obtain ⟨U,hU,rfl⟩ := numeral_strict_exhaust F u m hu
        exact ⟨U,hU,hy,(hE z hz U hU x hx).mp he⟩
    · rintro ⟨u,hu,hy,hr⟩
      exact Or.inr ⟨hG _,nv M u,(numeral_lt F u m).mpr hu,(hE z hz u hu x hx).mpr hr,hy⟩

theorem modRows_all (m : Nat) (hm : 0<m) (r : M.Num) (X : M.Str)
    (hTV : Satisfies M TV0Axiom) :
    ∃ Y : M.Str, M.bit (pairM M M.zero (nv M 0)) Y ∧
      (∀ i,M.le i r→RowOne M m Y i) ∧
      (∀ i,strict M i r→∀ a<m,∀ b<m,M.bit (pairM M i (nv M a)) Y→
        M.bit (pairM M (suc M i) (nv M b)) Y→
        (M.bit i X→b=(a+1)%m) ∧ (¬M.bit i X→b=a)) := by
  obtain ⟨Y,h0,hstep⟩ := actual_modCircuit F H s m hm r X hTV
  have hzero : RowOne M m Y M.zero := ⟨0,hm,fun x hx=>(h0 x hx).trans eq_comm⟩
  have hnext (i : M.Num) (hi : M.le i r) (hrow : RowOne M m Y i) :
      RowOne M m Y (suc M i) := by
    obtain ⟨a,ha,hrow⟩ := hrow
    by_cases hb : M.bit i X
    · refine ⟨(a+1)%m,Nat.mod_lt _ hm,?_⟩
      intro x hx
      rw [hstep i hi x hx]
      constructor
      · rintro ⟨u,hu,hy,hr⟩
        have he := (hrow u hu).mp hy
        subst u
        exact (hr.1 hb).symm
      · intro he
        exact ⟨a,ha,(hrow a ha).mpr rfl,fun _=>he.symm,fun h=>False.elim (h hb)⟩
    · refine ⟨a,ha,?_⟩
      intro x hx
      rw [hstep i hi x hx]
      constructor
      · rintro ⟨u,hu,hy,hr⟩
        have he := (hrow u hu).mp hy
        subst u
        exact (hr.2 hb).symm
      · intro he
        exact ⟨a,ha,(hrow a ha).mpr rfl,fun h=>False.elim (hb h),fun _=>he.symm⟩
  have hall (i : M.Num) (hi : M.le i r) : RowOne M m Y i := by
    apply (rowFormula_sem F H s m Y i (fun _=>M.zero)).mp
    apply bounded_induction F H (rowFormula m) (fun _=>M.zero) (fun _=>Y) i
    · exact (rowFormula_sem F H s m Y _ _).mpr hzero
    · intro j hj hprev
      apply (rowFormula_sem F H s m Y _ _).mpr
      exact hnext j (le_trans F H s _ _ _ hj.1 hi) ((rowFormula_sem F H s m Y _ _).mp hprev)
  refine ⟨Y,(h0 0 hm).mpr rfl,hall,?_⟩
  intro i hi a ha b hb hya hyb
  obtain ⟨u,hu,hy,hr⟩ := (hstep i hi.1 b hb).mp hyb
  obtain ⟨c,hc,hC⟩ := hall i hi.1
  have ha' := (hC a ha).mp hya
  have hu' := (hC u hu).mp hy
  have he : u=a := hu'.symm.trans ha'
  rw [he] at hr
  exact hr

#print axioms rowFormula_sem
#print axioms actual_modCircuit
#print axioms modRows_all
end
end ATG.GuardedResourcePrograms
