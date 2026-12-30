import GuardClosure2733
namespace ATG.PAResearch.L2733
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2589
open ATG.PAResearch.L2709 ATG.PAResearch.L2669
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

def eqLeaves (u v w:PATerm):List PATerm:=
  let p:=eqCodeT u v
  [eqCodeT u u,impT p (eqCodeT v u),
   impT p (impT (eqCodeT v w) (eqCodeT u w)),
   impT p (eqCodeT (succCodeT u) (succCodeT v)),
   impT p (eqCodeT (addCodeT u w) (addCodeT v w)),
   impT p (eqCodeT (addCodeT w u) (addCodeT w v)),
   impT p (eqCodeT (mulCodeT u w) (mulCodeT v w)),
   impT p (eqCodeT (mulCodeT w u) (mulCodeT w v))]
def eqLeavesD:DFormula:=.ex (.ex (.ex (dand
  (termGuardAt (.var 2)) (dand (termGuardAt (.var 1)) (dand (termGuardAt (.var 0))
    (codeUnionD (.var 3) (eqLeaves (.var 2) (.var 1) (.var 0))))))))
def eqLeavesSigma:Sigma eqLeavesD:=sigma_ex (sigma_ex (sigma_ex
  (sigma_and (termGuardAtSigma _) (sigma_and (termGuardAtSigma _)
    (sigma_and (termGuardAtSigma _) (codeUnionSigma _ _))))))
def eqLeavesM (A:Arithmetic)(u v w:A.α):List A.α:=
  let p:=eqCodeM A u v
  [eqCodeM A u u,impM A p (eqCodeM A v u),
   impM A p (impM A (eqCodeM A v w) (eqCodeM A u w)),
   impM A p (eqCodeM A (succCodeM A u) (succCodeM A v)),
   impM A p (eqCodeM A (addCodeM A u w) (addCodeM A v w)),
   impM A p (eqCodeM A (addCodeM A w u) (addCodeM A w v)),
   impM A p (eqCodeM A (mulCodeM A u w) (mulCodeM A v w)),
   impM A p (eqCodeM A (mulCodeM A w u) (mulCodeM A w v))]
def EqLeafRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃u v w,TermGuard A P u∧TermGuard A P v∧TermGuard A P w∧c∈eqLeavesM A u v w

theorem eqLeaves_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ eqLeavesD↔EqLeafRel A P (ρ 0):=by
  change (∃u v w,feval A (push w (push v (push u ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,guardAt_model A P,codeUnion_model]
  change (∃u v w,TermGuard A P u∧TermGuard A P v∧TermGuard A P w∧
    ∃t∈eqLeaves (.var 2) (.var 1) (.var 0),ρ 0=teval A (push w (push v (push u ρ))) t)↔_
  have hmap (u v w:A.α):(eqLeaves (.var 2) (.var 1) (.var 0)).map
    (fun t=>teval A (push w (push v (push u ρ))) t)=eqLeavesM A u v w:=rfl
  constructor
  · rintro ⟨u,v,w,hu,hv,hw,t,ht,he⟩
    refine ⟨u,v,w,hu,hv,hw,?_⟩
    rw [←hmap,he]
    exact List.mem_map_of_mem ht
  · rintro ⟨u,v,w,hu,hv,hw,h⟩
    rw [←hmap] at h
    obtain ⟨t,ht,he⟩:=List.mem_map.mp h
    exact ⟨u,v,w,hu,hv,hw,t,ht,he.symm⟩

theorem subst_lift (s t:PATerm):substT (instMap s) (liftT t)=t:=by
  induction t <;> simp_all [substT,liftT,instMap]

-- Ordinary actual Hilbert proof of equality transport with explicit
-- substitution context, avoiding an unverified equational oracle.
theorem congruence_leaf (a b s t:PATerm)(ctx:DFormula)
    (h1:instAny ctx a=.eq s s)(h2:instAny ctx b=.eq s t):
    Nonempty (HilbertPA (.imp (.eq a b) (.eq s t))):=by
  have hp:=HilbertPA.eq_sub ctx a b
  rw [h1,h2] at hp
  have q:HLocal [.eq a b] (.eq s t):=.mp (.mp (.closed hp) (.hyp (by simp))) (.closed (.refl _))
  obtain ⟨r⟩:=discharge q
  exact local_empty r

theorem hilbert_eq_sym (a b:PATerm):Nonempty (HilbertPA (.imp (.eq a b) (.eq b a))):=by
  let ctx:DFormula:=.eq (.var 0) (liftT a)
  have hp:=HilbertPA.eq_sub ctx a b
  have h1:instAny ctx a=.eq a a:=by simp [ctx,instAny,substF,substT,instMap,subst_lift]
  have h2:instAny ctx b=.eq b a:=by simp [ctx,instAny,substF,substT,instMap,subst_lift]
  rw [h1,h2] at hp
  have q:HLocal [.eq a b] (.eq b a):=.mp (.mp (.closed hp) (.hyp (by simp))) (.closed (.refl _))
  obtain ⟨r⟩:=discharge q
  exact local_empty r

theorem hilbert_eq_trans (a b c:PATerm):
    Nonempty (HilbertPA (.imp (.eq a b) (.imp (.eq b c) (.eq a c)))):=by
  let ctx:DFormula:=.eq (liftT a) (.var 0)
  have hp:=HilbertPA.eq_sub ctx b c
  have h1:instAny ctx b=.eq a b:=by simp [ctx,instAny,substF,substT,instMap,subst_lift]
  have h2:instAny ctx c=.eq a c:=by simp [ctx,instAny,substF,substT,instMap,subst_lift]
  rw [h1,h2] at hp
  have q:HLocal [.eq b c,.eq a b] (.eq a c):=
    .mp (.mp (.closed hp) (.hyp (by simp))) (.hyp (by simp))
  obtain ⟨r⟩:=discharge q
  obtain ⟨s⟩:=discharge r
  exact local_empty s

def eqFormulas (u v w:PATerm):List DFormula:=
  let p:=DFormula.eq u v
  [.eq u u,.imp p (.eq v u),
   .imp p (.imp (.eq v w) (.eq u w)),
   .imp p (.eq (.succ u) (.succ v)),
   .imp p (.eq (.add u w) (.add v w)),
   .imp p (.eq (.add w u) (.add w v)),
   .imp p (.eq (.mul u w) (.mul v w)),
   .imp p (.eq (.mul w u) (.mul w v))]

theorem eqFormulas_proven (u v w:PATerm)(f:DFormula)(hf:f∈eqFormulas u v w):Nonempty (HilbertPA f):=by
  simp only [eqFormulas,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with he|he|he|he|he|he|he|he
  · subst f;exact ⟨.refl _⟩
  · subst f;exact hilbert_eq_sym u v
  · subst f;exact hilbert_eq_trans u v w
  · subst f
    apply congruence_leaf u v _ _ (.eq (liftT (.succ u)) (.succ (.var 0))) <;>
      simp [instAny,substF,substT,instMap,subst_lift]
  · subst f
    apply congruence_leaf u v _ _ (.eq (liftT (.add u w)) (.add (.var 0) (liftT w))) <;>
      simp [instAny,substF,substT,instMap,subst_lift]
  · subst f
    apply congruence_leaf u v _ _ (.eq (liftT (.add w u)) (.add (liftT w) (.var 0))) <;>
      simp [instAny,substF,substT,instMap,subst_lift]
  · subst f
    apply congruence_leaf u v _ _ (.eq (liftT (.mul u w)) (.mul (.var 0) (liftT w))) <;>
      simp [instAny,substF,substT,instMap,subst_lift]
  · subst f
    apply congruence_leaf u v _ _ (.eq (liftT (.mul w u)) (.mul (liftT w) (.var 0))) <;>
      simp [instAny,substF,substT,instMap,subst_lift]

theorem eqLeaves_standard (c:Nat)(h:EqLeafRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨u,v,w,hu,hv,hw,hc⟩:=h
  obtain ⟨a,ha⟩:=guard_standard u hu
  obtain ⟨b,hb⟩:=guard_standard v hv
  obtain ⟨d,hd⟩:=guard_standard w hw
  rw [←ha,←hb,←hd] at hc
  have hmap:eqLeavesM StandardNat (gnumTerm a) (gnumTerm b) (gnumTerm d)=(eqFormulas a b d).map gnumDF:=rfl
  rw [hmap] at hc
  obtain ⟨f,hf,he⟩:=List.mem_map.mp hc
  exact ⟨f,he,eqFormulas_proven a b d f hf⟩

#print axioms eqLeaves_model
#print axioms eqLeavesSigma
#print axioms hilbert_eq_sym
#print axioms hilbert_eq_trans
#print axioms eqFormulas_proven
#print axioms eqLeaves_standard
end ATG.PAResearch.L2733
