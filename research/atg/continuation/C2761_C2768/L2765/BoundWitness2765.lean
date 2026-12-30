import DualLiteral2757
namespace ATG.PAResearch.L2765
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2669 ATG.PAResearch.L2709 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733
open ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

theorem subst_dlt (s:TS)(a b:PATerm):
    substF s (dlt a b)=dlt (substT s a) (substT s b):=by
  simp only [dlt,substF,substT,under,L2621.subst_lift]

theorem inst_bound_body (f:DFormula)(t w:PATerm):
    instAny (dand (dlt (.var 0) (liftT t)) f) w=dand (dlt w t) (instAny f w):=by
  change dand (substF (instMap w) (dlt (.var 0) (liftT t))) (instAny f w)=_
  rw [subst_dlt,L2733.subst_lift]
  rfl

-- Two actual old Hilbert derivations for witnessed bounded quantifiers,
-- including the actual historical double-negated forall encoding.
theorem actual_bounded_exists_intro (f:DFormula)(t w:PATerm):
    Nonempty (HilbertPA (.imp (dlt w t) (.imp (instAny f w) (dexBelow t f)))):=by
  change DProof (dlt w t) (.imp (instAny f w) (dexBelow t f))
  apply dImpIntro
  change DProof (dand (dlt w t) (instAny f w)) (.ex (dand (dlt (.var 0) (liftT t)) f))
  apply dExIntro (t:=w)
  rw [inst_bound_body]
  exact dHyp _

theorem actual_bounded_forall_false (f:DFormula)(t w:PATerm):
    Nonempty (HilbertPA (.imp (dlt w t) (.imp (.neg (instAny f w)) (.neg (dallBelow t f))))) :=by
  change DProof (dlt w t) (.imp (.neg (instAny f w)) (.neg (dallBelow t f)))
  apply dImpIntro
  let Γ:=dand (dlt w t) (.neg (instAny f w))
  have h:=dAnd (dLeft (dlt w t) (.neg (instAny f w))) (dRight (dlt w t) (.neg (instAny f w)))
  have h₁:DProof Γ (.imp (dlt w t) (.imp (instAny (.neg f) w) (dexBelow t (.neg f)))):=
    dClosed Γ (actual_bounded_exists_intro (.neg f) t w)
  have h₂:=dMP (dMP h₁ (dLeft (dlt w t) (.neg (instAny f w)))) (dRight (dlt w t) (.neg (instAny f w)))
  exact dMP (dClosed Γ (hilbert_dni (dexBelow t (.neg f)))) h₂

-- Historical exact code of the closed witnessed inequality dlt w t,
-- and positive bounded existential, with closed term operands.
def ltClosedT (w t:PATerm):PATerm:=exCodeT (eqCodeT (addCodeT w (succCodeT .zero)) t)
def ltClosedM (A:Arithmetic)(w t:A.α):A.α:=exCodeM A (eqCodeM A (addCodeM A w (succCodeM A A.zero)) t)
def boundedExT (t f:PATerm):PATerm:=exCodeT (negT (impT (ltBodyT t) (negT f)))
def boundedExM (A:Arithmetic)(t f:A.α):A.α:=exCodeM A (negM A (impM A (ltBodyM A t) (negM A f)))
theorem ltClosed_standard (w t:PATerm)(hw:ClosedTerm w)(ht:ClosedTerm t):
    ltClosedM StandardNat (gnumTerm w) (gnumTerm t)=gnumDF (dlt w t):=by
  simp only [dlt,closed_lift hw,closed_lift ht]
  rfl
theorem boundedEx_standard (t:PATerm)(f:DFormula)(ht:ClosedTerm t):
    boundedExM StandardNat (gnumTerm t) (gnumDF f)=gnumDF (dexBelow t f):=by
  simp only [dexBelow,dlt,closed_lift ht]
  rfl

def witnessLeaves (w t f g:PATerm):List PATerm:=
  [impT (ltClosedT w t) (impT g (boundedExT t f)),
   impT (ltClosedT w t) (impT (negT g) (negT (boundedAllT t f)))]
def witnessLeavesD:DFormula:=.ex (.ex (.ex (.ex (dand
  (termGuardAt (.var 3)) (dand (termGuardAt (.var 2)) (dand (subFormAt (.var 3) (.var 1) (.var 0))
    (codeUnionD (.var 4) (witnessLeaves (.var 3) (.var 2) (.var 1) (.var 0)))))))))
def witnessLeavesSigma:Sigma witnessLeavesD:=sigma_ex (sigma_ex (sigma_ex (sigma_ex
  (sigma_and (termGuardAtSigma _) (sigma_and (termGuardAtSigma _) (sigma_and (subFormAtSigma _ _ _) (codeUnionSigma _ _)))))))
def witnessLeavesM (A:Arithmetic)(w t f g:A.α):List A.α:=
  [impM A (ltClosedM A w t) (impM A g (boundedExM A t f)),
   impM A (ltClosedM A w t) (impM A (negM A g) (negM A (boundedAllM A t f)))]
def WitnessLeafRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃w t f g,TermGuard A P w∧TermGuard A P t∧SubFormGuard A P w f g∧c∈witnessLeavesM A w t f g

theorem witnessLeaves_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ witnessLeavesD↔WitnessLeafRel A P (ρ 0):=by
  change (∃w t f g,feval A (push g (push f (push t (push w ρ)))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,guardAt_model A P,subFormAt_model A P,codeUnion_model]
  change (∃w t f g,TermGuard A P w∧TermGuard A P t∧SubFormGuard A P w f g∧
    ∃x∈witnessLeaves (.var 3) (.var 2) (.var 1) (.var 0),ρ 0=teval A (push g (push f (push t (push w ρ)))) x)↔_
  have hm (w t f g:A.α):(witnessLeaves (.var 3) (.var 2) (.var 1) (.var 0)).map
      (fun x=>teval A (push g (push f (push t (push w ρ)))) x)=witnessLeavesM A w t f g:=rfl
  constructor
  · rintro ⟨w,t,f,g,hw,ht,hs,x,hx,he⟩
    refine ⟨w,t,f,g,hw,ht,hs,?_⟩
    rw [←hm,he];exact List.mem_map_of_mem hx
  · rintro ⟨w,t,f,g,hw,ht,hs,h⟩
    rw [←hm] at h
    obtain ⟨x,hx,he⟩:=List.mem_map.mp h
    exact ⟨w,t,f,g,hw,ht,hs,x,hx,he.symm⟩

theorem witnessLeaf_standard (c:Nat)(h:WitnessLeafRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨u,v,f,g,hu,hv,hs,hc⟩:=h
  obtain ⟨w,hw,⟨hclw⟩⟩:=guard_standard_closed u hu
  obtain ⟨t,ht,⟨hclt⟩⟩:=guard_standard_closed v hv
  rw [←hw] at hs
  obtain ⟨p,hp,hi⟩:=subForm_standard w f g hs
  simp only [witnessLeavesM,List.mem_cons,List.not_mem_nil,or_false] at hc
  rcases hc with he|he
  · refine ⟨.imp (dlt w t) (.imp (instAny p w) (dexBelow t p)),?_,actual_bounded_exists_intro p t w⟩
    rw [←impM_std,←impM_std,he,←hw,←ht,←hp,←hi,ltClosed_standard w t hclw hclt,boundedEx_standard t p hclt]
  · refine ⟨.imp (dlt w t) (.imp (.neg (instAny p w)) (.neg (dallBelow t p))),?_,actual_bounded_forall_false p t w⟩
    rw [←impM_std,←impM_std,he,←hw,←ht,←hp,←hi,ltClosed_standard w t hclw hclt,boundedAll_standard t p hclt]
    rfl

#print axioms actual_bounded_exists_intro
#print axioms actual_bounded_forall_false
#print axioms witnessLeaves_model
#print axioms witnessLeaf_standard
end ATG.PAResearch.L2765
