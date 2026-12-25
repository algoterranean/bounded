import PaperIIINativeStateOr

namespace ATGPaperIIINativePlan
set_option linter.unusedSectionVars false
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep
open ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF ATGPaperIIINativeRuleLookup ATGPaperIIINativeStateOr

structure RuleOut (M : Model) where
  dest : M.Num
  w0 : M.Num
  w1 : M.Num
  inAct : M.Num
  mv0 : M.Num
  mv1 : M.Num
  emit : M.Num

def rowOut (M : Model) (row : Row) : RuleOut M :=
  ⟨nv M row.dest,nv M (row.actions.getD 0 0),nv M (row.actions.getD 1 0),
    nv M (row.actions.getD 2 0),nv M (row.actions.getD 3 0),nv M (row.actions.getD 4 0),
    nv M (row.actions.getD 5 0)⟩

def frozenOut (M : Model) (S : Selector M) : RuleOut M :=
  ⟨S.c,S.d0,S.d1,M.one,M.one,M.one,M.zero⟩

def RuleFor (M : Model) (C : Code) (S : Selector M) (R : RuleOut M) : Prop :=
  (strict M S.c (nv M C.q) ∧ ∃ k<C.rows.length,
    scanRowM M S.c S.insym S.d0 S.d1=nv M k ∧ R=rowOut M (C.rows.getD k (defaultRow C.q))) ∨
  (M.le (nv M C.q) S.c ∧ R=frozenOut M S)

def RuleBounds (M : Model) (C : Code) (R : RuleOut M) : Prop :=
  M.le R.dest (nv M (C.q+1)) ∧ M.le R.w0 (nv M 2) ∧ M.le R.w1 (nv M 2) ∧
  M.le R.inAct (nv M 2) ∧ M.le R.mv0 (nv M 2) ∧ M.le R.mv1 (nv M 2) ∧ M.le R.emit (nv M 2)

theorem ruleFor_total_unique (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (E0 : Bits) (C : Code) (hp : parseMarked .search E0=some C)
    (S : Selector M) (hc : M.le S.c (nv M (C.q+1))) (ha : M.le S.insym (nv M 3))
    (h0 : M.le S.d0 (nv M 2)) (h1 : M.le S.d1 (nv M 2)) :
    ∃ R,RuleBounds M C R ∧ RuleFor M C S R ∧ ∀ R',RuleFor M C S R'→R'=R := by
  let BF:=basic_facts M HV s
  by_cases live:strict M S.c (nv M C.q)
  · obtain ⟨c,hc',hcEq⟩ := numeral_strict_exhaust BF S.c C.q live
    obtain ⟨a,ha',haEq⟩ := numeral_exhaust BF S.insym 3 ha
    obtain ⟨u,hu,huEq⟩ := numeral_exhaust BF S.d0 2 h0
    obtain ⟨v,hv,hvEq⟩ := numeral_exhaust BF S.d1 2 h1
    have ha'' : a<4 := by omega
    have hu' : u<3 := by omega
    have hv' : v<3 := by omega
    let k:=36*c+9*a+3*u+v
    let row:=C.rows.getD k (defaultRow C.q)
    obtain ⟨hk,hd,hfields⟩ := fixed_rule_legal C E0 hp c a u v hc' ha'' hu' hv'
    have hidx : scanRowM M S.c S.insym S.d0 S.d1=nv M k := by
      rw [hcEq,haEq,huEq,hvEq,scanRowM_nv M BF]
    have hb (j : Nat) (hj : j<6) : M.le (nv M (row.actions.getD j 0)) (nv M 2) :=
      nv_le BF _ _ (by have hh:=hfields j hj; change row.actions.getD j 0<3 at hh; omega)
    refine ⟨rowOut M row,⟨nv_le BF _ _ hd,hb 0 (by decide),hb 1 (by decide),hb 2 (by decide),
      hb 3 (by decide),hb 4 (by decide),hb 5 (by decide)⟩,Or.inl ⟨live,k,hk,hidx,rfl⟩,?_⟩
    intro R' H
    rcases H with ⟨_,k',_,hidx',he⟩|⟨hfr,_⟩
    · have heK := (numeral_eq BF _ _).mp (hidx'.symm.trans hidx)
      subst k'; exact he
    · exact False.elim (live.2 (BF.B7 _ _ live.1 hfr))
  · have hfr : M.le (nv M C.q) S.c := by
      rcases BF.B10 S.c (nv M C.q) with h|h
      · have he : S.c=nv M C.q := Classical.byContradiction (fun he=>live ⟨h,he⟩)
        rw [he]; exact le_refl BF _
      · exact h
    have hOne : M.le M.one (nv M 2) := by rw [← nv_one BF HV s]; exact nv_le BF 1 2 (by decide)
    refine ⟨frozenOut M S,⟨hc,h0,h1,hOne,hOne,hOne,BF.B9 _⟩,Or.inr ⟨hfr,rfl⟩,?_⟩
    intro R' H
    rcases H with ⟨hl,_⟩|⟨_,he⟩
    · exact False.elim (live hl)
    · exact he

def Move (M : Model) (old new a : M.Num) : Prop :=
  (a=M.zero ∧ ((old=M.zero ∧ new=M.zero) ∨ old=suc M new)) ∨
  (a=M.one ∧ old=new) ∨ (a=nv M 2 ∧ new=suc M old)

def Emit (M : Model) (old new a : M.Num) : Prop :=
  (a=M.zero ∧ new=old) ∨ (a≠M.zero ∧ new=suc M old)

variable {M : Model} (BF : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include BF HV s

theorem oneDistinct : M.one≠M.zero ∧ nv M 2≠M.zero ∧ nv M 2≠M.one := by
  rw [← nv_one BF HV s]
  exact ⟨nv_ne BF 1 0 (by decide),nv_ne BF 2 0 (by decide),nv_ne BF 2 1 (by decide)⟩

theorem move_total (old a i : M.Num) (ha : M.le a (nv M 2)) (hi : M.le old i) :
    ∃ new,M.le new (suc M i) ∧ Move M old new a := by
  classical
  obtain ⟨A,hA,rfl⟩ := numeral_exhaust BF a 2 ha
  have he:A=0 ∨ A=1 ∨ A=2 := by omega
  rcases he with rfl|rfl|rfl
  · by_cases hz : old=M.zero
    · exact ⟨M.zero,BF.B9 _,Or.inl ⟨rfl,Or.inl ⟨hz,rfl⟩⟩⟩
    · obtain ⟨j,hj,e⟩ := BF.B12 old hz
      exact ⟨j,le_suc BF _ _ (le_trans BF HV s _ _ _ hj hi),Or.inl ⟨rfl,Or.inr e.symm⟩⟩
  · exact ⟨old,le_suc BF _ _ hi,Or.inr (Or.inl ⟨nv_one BF HV s,rfl⟩)⟩
  · exact ⟨suc M old,suc_le_suc BF _ _ hi,Or.inr (Or.inr ⟨rfl,rfl⟩)⟩

theorem move_unique (old a new new' : M.Num) (H : Move M old new a) (G : Move M old new' a) : new'=new := by
  obtain ⟨h10,h20,h21⟩ := oneDistinct BF HV s
  rcases H with ⟨rfl,H⟩|⟨rfl,H⟩|⟨rfl,H⟩ <;> rcases G with ⟨h,G⟩|⟨h,G⟩|⟨h,G⟩
  · rcases H with ⟨rfl,rfl⟩|H <;> rcases G with ⟨G0,rfl⟩|G
    · rfl
    · exact False.elim (BF.B1 _ G.symm)
    · exact False.elim (BF.B1 _ (H.symm.trans G0))
    · exact BF.B2 _ _ (G.symm.trans H)
  · exact False.elim (h10 h.symm)
  · exact False.elim (h20 h.symm)
  · exact False.elim (h10 h)
  · exact G.symm.trans H
  · exact False.elim (h21 h.symm)
  · exact False.elim (h20 h)
  · exact False.elim (h21 h)
  · exact G.trans H.symm

theorem input_move_total (old a lim : M.Num) (ha : M.le a (nv M 2)) (hi : M.le old lim) :
    ∃ new,M.le new lim ∧ inputMoveM M old new a lim := by
  classical
  obtain ⟨A,hA,rfl⟩ := numeral_exhaust BF a 2 ha
  have he:A=0 ∨ A=1 ∨ A=2 := by omega
  rcases he with rfl|rfl|rfl
  · by_cases hz : old=M.zero
    · exact ⟨M.zero,BF.B9 _,Or.inl ⟨rfl,Or.inl ⟨hz,rfl⟩⟩⟩
    · obtain ⟨j,hj,e⟩ := BF.B12 old hz
      exact ⟨j,le_trans BF HV s _ _ _ hj hi,Or.inl ⟨rfl,Or.inr e.symm⟩⟩
  · exact ⟨old,hi,Or.inr (Or.inl ⟨nv_one BF HV s,rfl⟩)⟩
  · by_cases heq:old=lim
    · exact ⟨old,hi,Or.inr (Or.inr ⟨rfl,Or.inl ⟨heq,rfl⟩⟩)⟩
    · exact ⟨suc M old,suc_le_of_strict BF _ _ ⟨hi,heq⟩,Or.inr (Or.inr ⟨rfl,Or.inr ⟨⟨hi,heq⟩,rfl⟩⟩)⟩

theorem input_move_unique (old a lim new new' : M.Num)
    (H : inputMoveM M old new a lim) (G : inputMoveM M old new' a lim) : new'=new := by
  obtain ⟨h10,h20,h21⟩ := oneDistinct BF HV s
  rcases H with ⟨rfl,H⟩|⟨rfl,H⟩|⟨rfl,H⟩ <;> rcases G with ⟨h,G⟩|⟨h,G⟩|⟨h,G⟩
  · exact move_unique BF HV s old M.zero new new' (Or.inl ⟨rfl,H⟩) (Or.inl ⟨rfl,G⟩)
  · exact False.elim (h10 h.symm)
  · exact False.elim (h20 h.symm)
  · exact False.elim (h10 h)
  · exact G.symm.trans H
  · exact False.elim (h21 h.symm)
  · exact False.elim (h20 h)
  · exact False.elim (h21 h)
  · rcases H with ⟨he,H⟩|⟨hlt,H⟩ <;> rcases G with ⟨he',G⟩|⟨hlt',G⟩
    · exact G.trans H.symm
    · exact False.elim (hlt'.2 he)
    · exact False.elim (hlt.2 he')
    · exact G.trans H.symm

theorem emit_total (old a i : M.Num) (hi : M.le old i) :
    ∃ new,M.le new (suc M i) ∧ Emit M old new a := by
  classical
  by_cases he:a=M.zero
  · exact ⟨old,le_suc BF _ _ hi,Or.inl ⟨he,rfl⟩⟩
  · exact ⟨suc M old,suc_le_suc BF _ _ hi,Or.inr ⟨he,rfl⟩⟩

theorem emit_unique (old a new new' : M.Num) (H : Emit M old new a) (G : Emit M old new' a) :
    new'=new := by
  rcases H with ⟨h,e⟩|⟨h,e⟩ <;> rcases G with ⟨h',e'⟩|⟨h',e'⟩ <;> simp_all

structure Plan (M : Model) where
  rule : RuleOut M
  h : M.Num
  h0 : M.Num
  h1 : M.Num
  l : M.Num

def PlanFor (M : Model) (C : Code) (n : M.Num) (S : Selector M) (P : Plan M) : Prop :=
  RuleFor M C S P.rule ∧ inputMoveM M S.h P.h P.rule.inAct (suc M n) ∧
  Move M S.h0 P.h0 P.rule.mv0 ∧ Move M S.h1 P.h1 P.rule.mv1 ∧ Emit M S.l P.l P.rule.emit

def PlanBounds (M : Model) (C : Code) (n i : M.Num) (P : Plan M) : Prop :=
  RuleBounds M C P.rule ∧ M.le P.h (suc M n) ∧
    M.le P.h0 (suc M i) ∧ M.le P.h1 (suc M i) ∧ M.le P.l (suc M i)

theorem plan_total_unique (E0 : Bits) (C : Code) (hp : parseMarked .search E0=some C)
    (n T i : M.Num) (F : M.Str) (S : Selector M)
    (H : StaticSelected M (nv M C.q) n T i F S) :
    ∃ P,PlanBounds M C n i P ∧ PlanFor M C n S P ∧ ∀ Q,PlanFor M C n S Q→Q=P := by
  obtain ⟨hc,hh,h0i,_,h1i,_,hli,_,_,ha,hd0,hd1⟩ := H
  obtain ⟨R,hR,hF,hU⟩ := ruleFor_total_unique M HV s E0 C hp S hc ha hd0 hd1
  obtain ⟨hD,hw0,hw1,hA,hM0,hM1,hE⟩ := hR
  obtain ⟨h,hh',hI⟩ := input_move_total BF HV s S.h R.inAct (suc M n) hA hh
  obtain ⟨h0,h0',hM0'⟩ := move_total BF HV s S.h0 R.mv0 i hM0 h0i
  obtain ⟨h1,h1',hM1'⟩ := move_total BF HV s S.h1 R.mv1 i hM1 h1i
  obtain ⟨l,hl',hE'⟩ := emit_total BF HV s S.l R.emit i hli
  refine ⟨⟨R,h,h0,h1,l⟩,⟨⟨hD,hw0,hw1,hA,hM0,hM1,hE⟩,hh',h0',h1',hl'⟩,
    ⟨hF,hI,hM0',hM1',hE'⟩,?_⟩
  rintro ⟨R',h',a',b',l'⟩ ⟨hF',hI',ha',hb',he'⟩
  have heR : R'=R := hU R' hF'
  subst R'
  have eh : h'=h := input_move_unique BF HV s _ _ _ _ _ hI hI'
  have ea : a'=h0 := move_unique BF HV s _ _ _ _ hM0' ha'
  have eb : b'=h1 := move_unique BF HV s _ _ _ _ hM1' hb'
  have el : l'=l := emit_unique BF HV s _ _ _ _ hE' he'
  subst h' a' b' l'
  rfl

end ATGPaperIIINativePlan
#print axioms ATGPaperIIINativePlan.ruleFor_total_unique
#print axioms ATGPaperIIINativePlan.oneDistinct
#print axioms ATGPaperIIINativePlan.move_total
#print axioms ATGPaperIIINativePlan.move_unique
#print axioms ATGPaperIIINativePlan.input_move_total
#print axioms ATGPaperIIINativePlan.input_move_unique
#print axioms ATGPaperIIINativePlan.emit_total
#print axioms ATGPaperIIINativePlan.emit_unique
#print axioms ATGPaperIIINativePlan.plan_total_unique
