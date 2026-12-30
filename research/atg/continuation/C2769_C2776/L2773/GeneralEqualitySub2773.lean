import NestedLiteral2773
namespace ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2709 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2669
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Direct equality substitution leaf for arbitrary quantified formulas.
-- Shared body code guarded by BOTH actual depth-zero instantiation traces.
def genEqSubT (s t u v:PATerm):PATerm:=impT (eqCodeT s t) (impT u v)
def genEqSubM (A:Arithmetic)(s t u v:A.α):A.α:=impM A (eqCodeM A s t) (impM A u v)
-- Env initial [c], bind s,t,f,u,v -> [v,u,f,t,s,c].
def genEqSubD:DFormula:=.ex (.ex (.ex (.ex (.ex (dand
  (termGuardAt (.var 4)) (dand (termGuardAt (.var 3))
    (dand (depthFormAt .zero (.var 4) (.var 2) (.var 1))
      (dand (depthFormAt .zero (.var 3) (.var 2) (.var 0))
        (.eq (.var 5) (genEqSubT (.var 4) (.var 3) (.var 1) (.var 0)))))))))))
def genEqSubSigma:Sigma genEqSubD:=sigma_ex (sigma_ex (sigma_ex (sigma_ex (sigma_ex
  (sigma_and (termGuardAtSigma _) (sigma_and (termGuardAtSigma _)
    (sigma_and (depthFormAtSigma _ _ _ _)
      (sigma_and (depthFormAtSigma _ _ _ _) (sigma_of_bounded (.eq _ _))))))))))
def GenEqSubRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃s t f u v,TermGuard A P s∧TermGuard A P t∧DepthFormGuard A P A.zero s f u∧DepthFormGuard A P A.zero t f v∧
    c=genEqSubM A s t u v
theorem genEqSub_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ genEqSubD↔GenEqSubRel A P (ρ 0):=by
  change (∃s t f u v,feval A (push v (push u (push f (push t (push s ρ))))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,guardAt_model A P,depthFormAt_model A P]
  rfl

theorem genEqSub_standard (c:Nat)(h:GenEqSubRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨s,t,f,u,v,hs,ht,hu,hv,hc⟩:=h
  obtain ⟨a,ha,⟨hca⟩⟩:=guard_standard_closed s hs
  obtain ⟨b,hb,⟨hcb⟩⟩:=guard_standard_closed t ht
  rw [←ha] at hu
  rw [←hb] at hv
  obtain ⟨p,hp,hu'⟩:=depthForm_standard a hca 0 f u hu
  obtain ⟨q,hq,hv'⟩:=depthForm_standard b hcb 0 f v hv
  have hpq:p=q:=gnum_inj (hp.trans hq.symm)
  subst q
  have hur:gnumDF (instAny p a)=u:=hu'
  have hvr:gnumDF (instAny p b)=v:=hv'
  refine ⟨.imp (.eq a b) (.imp (instAny p a) (instAny p b)),?_,⟨.eq_sub p a b⟩⟩
  rw [hc,←ha,←hb,←hur,←hvr]
  rfl

-- Concrete arbitrary-model constructor for a fixed context formula with
-- one substituted free variable and arbitrary nested binders.
theorem genEqSub_context (A:Arithmetic.{0})(P:ModelsPA A)(σ:A.Env)(hσ:∀i,TermGuard A P (σ i))
    (s t:A.α)(hs:TermGuard A P s)(ht:TermGuard A P t)(p:DFormula):
    GenEqSubRel A P (genEqSubM A s t (formM A (push s σ) 0 p) (formM A (push t σ) 0 p)):=
  ⟨s,t,formM A σ 1 p,_,_,hs,ht,form_sub A P σ hσ 0 s p,form_sub A P σ hσ 0 t p,rfl⟩

#print axioms genEqSub_model
#print axioms genEqSubSigma
#print axioms genEqSub_standard
#print axioms genEqSub_context
end ATG.PAResearch.L2773
