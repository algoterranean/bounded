import OrderSchemas2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773 PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2709 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733
open ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2669
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

def leClosedT (s t:PATerm):PATerm:=exCodeT (eqCodeT (addCodeT s .zero) t)
def leClosedM (A:Arithmetic)(s t:A.α):A.α:=exCodeM A (eqCodeM A (addCodeM A s A.zero) t)
def orderLeaves (s t:PATerm):List PATerm:=
  [negT (ltClosedT s zeroCodeT),
   impT (ltClosedT s (succCodeT t)) (impT (negT (ltClosedT s t)) (eqCodeT s t)),
   impT (leClosedT s t) (ltClosedT s (succCodeT t)),
   impT (ltClosedT s (succCodeT t)) (leClosedT s t)]
def orderLeavesM (A:Arithmetic)(s t:A.α):List A.α:=
  [negM A (ltClosedM A s (zeroCodeM A)),
   impM A (ltClosedM A s (succCodeM A t)) (impM A (negM A (ltClosedM A s t)) (eqCodeM A s t)),
   impM A (leClosedM A s t) (ltClosedM A s (succCodeM A t)),
   impM A (ltClosedM A s (succCodeM A t)) (leClosedM A s t)]
def orderLeavesD:DFormula:=.ex (.ex (dand (termGuardAt (.var 1))
  (dand (termGuardAt (.var 0)) (codeUnionD (.var 2) (orderLeaves (.var 1) (.var 0))))))
def orderLeavesSigma:Sigma orderLeavesD:=sigma_ex (sigma_ex
  (sigma_and (termGuardAtSigma _) (sigma_and (termGuardAtSigma _) (codeUnionSigma _ _))))
def OrderLeafRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃s t,TermGuard A P s∧TermGuard A P t∧c∈orderLeavesM A s t

theorem orderLeaves_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ orderLeavesD↔OrderLeafRel A P (ρ 0):=by
  change (∃s t,feval A (push t (push s ρ)) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,guardAt_model A P,codeUnion_model]
  change (∃s t,TermGuard A P s∧TermGuard A P t∧
    ∃v∈orderLeaves (.var 1) (.var 0),ρ 0=teval A (push t (push s ρ)) v)↔_
  have hm (s t:A.α):(orderLeaves (.var 1) (.var 0)).map
    (fun v=>teval A (push t (push s ρ)) v)=orderLeavesM A s t:=rfl
  constructor
  · rintro ⟨s,t,hs,ht,v,hv,he⟩
    refine ⟨s,t,hs,ht,?_⟩
    rw [←hm,he];exact List.mem_map_of_mem hv
  · rintro ⟨s,t,hs,ht,h⟩
    rw [←hm] at h
    obtain ⟨v,hv,he⟩:=List.mem_map.mp h
    exact ⟨s,t,hs,ht,v,hv,he.symm⟩

theorem leClosed_standard (s t:PATerm)(hs:ClosedTerm s)(ht:ClosedTerm t):
    leClosedM StandardNat (gnumTerm s) (gnumTerm t)=gnumDF (dle s t):=by
  simp only [dle,closed_lift hs,closed_lift ht];rfl

def orderFormulas (s t:PATerm):List DFormula:=
  [.neg (dlt s .zero),.imp (dlt s (.succ t)) (dor (dlt s t) (.eq s t)),
   .imp (dle s t) (dlt s (.succ t)),.imp (dlt s (.succ t)) (dle s t)]

theorem orderFormulas_proven (s t:PATerm)(f:DFormula)(hf:f∈orderFormulas s t):
    Nonempty (HilbertPA f):=by
  simp only [orderFormulas,List.mem_cons,List.not_mem_nil,or_false] at hf
  rcases hf with h|h|h|h
  · subst f;exact dTopElim (dLtZero topD s)
  · subst f;exact actual_lt_split s t
  · subst f;exact actual_le_ltSucc s t
  · subst f;exact actual_ltSucc_le s t

theorem orderLeaves_standard (c:Nat)(h:OrderLeafRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨s,t,hs,ht,hc⟩:=h
  obtain ⟨u,hu,⟨hcu⟩⟩:=guard_standard_closed s hs
  obtain ⟨v,hv,⟨hcv⟩⟩:=guard_standard_closed t ht
  rw [←hu,←hv] at hc
  have hm:orderLeavesM StandardNat (gnumTerm u) (gnumTerm v)=(orderFormulas u v).map gnumDF:=by
    have h1:=ltClosed_standard u .zero hcu .zero
    have h2:=ltClosed_standard u v hcu hcv
    have h3:=ltClosed_standard u (.succ v) hcu (.succ hcv)
    have h4:=leClosed_standard u v hcu hcv
    simp only [orderLeavesM,orderFormulas,List.map_cons,List.map_nil,←negM_std,←impM_std]
    -- Exact constructor and all closed-term substitutions.
    change [negM StandardNat (ltClosedM StandardNat (gnumTerm u) (gnumTerm .zero)),
      impM StandardNat (ltClosedM StandardNat (gnumTerm u) (gnumTerm (.succ v))) (impM StandardNat (negM StandardNat (ltClosedM StandardNat (gnumTerm u) (gnumTerm v))) (gnumDF (.eq u v))),
      impM StandardNat (leClosedM StandardNat (gnumTerm u) (gnumTerm v)) (ltClosedM StandardNat (gnumTerm u) (gnumTerm (.succ v))),
      impM StandardNat (ltClosedM StandardNat (gnumTerm u) (gnumTerm (.succ v))) (leClosedM StandardNat (gnumTerm u) (gnumTerm v))]=_
    rw [h1,h2,h3,h4]
    rfl
  rw [hm] at hc
  obtain ⟨f,hf,he⟩:=List.mem_map.mp hc
  exact ⟨f,he,orderFormulas_proven u v f hf⟩

#print axioms orderLeaves_model
#print axioms orderLeavesSigma
#print axioms orderFormulas_proven
#print axioms orderLeaves_standard
end ATG.PAResearch.L2781
