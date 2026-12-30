import ExactBound2757
namespace ATG.PAResearch.L2757
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2669 ATG.PAResearch.L2709 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733
open ATG.PAResearch.L2741 ATG.PAResearch.L2749 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000

-- Exact code of ¬dexBelow t p for a closed bound term code t.
def boundedNegExT (t f:PATerm):PATerm:=negT (exCodeT (negT (impT (ltBodyT t) (negT f))))
def boundedNegExM (A:Arithmetic)(t f:A.α):A.α:=negM A (exCodeM A (negM A (impM A (ltBodyM A t) (negM A f))))
def boundedDualT (t f:PATerm):PATerm:=impT (boundedAllT t (negT f)) (boundedNegExT t f)
def boundedDualM (A:Arithmetic)(t f:A.α):A.α:=impM A (boundedAllM A t (negM A f)) (boundedNegExM A t f)

theorem boundedNegEx_standard (t:PATerm)(f:DFormula)(ht:ClosedTerm t):
    boundedNegExM StandardNat (gnumTerm t) (gnumDF f)=gnumDF (.neg (dexBelow t f)):=by
  simp only [dexBelow,dlt,closed_lift ht]
  rfl

def boundedDualD:DFormula:=.ex (.ex (.ex (dand
  (termGuardAt (.var 2)) (dand (subFormAt (.var 2) (.var 1) (.var 0))
    (.eq (.var 3) (boundedDualT (.var 2) (.var 1)))))))
def boundedDualSigma:Sigma boundedDualD:=sigma_ex (sigma_ex (sigma_ex
  (sigma_and (termGuardAtSigma _) (sigma_and (subFormAtSigma _ _ _) (sigma_of_bounded (.eq _ _))))))

def BoundedDualRel (A:Arithmetic.{0})(P:ModelsPA A)(c:A.α):Prop:=
  ∃t f g,TermGuard A P t∧SubFormGuard A P t f g∧c=boundedDualM A t f

theorem boundedDual_model (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    feval A ρ boundedDualD↔BoundedDualRel A P (ρ 0):=by
  change (∃t f g,feval A (push g (push f (push t ρ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,guardAt_model A P,subFormAt_model A P]
  rfl

theorem boundedDual_standard (c:Nat)(h:BoundedDualRel StandardNat StandardNat_PA c):
    ∃f:DFormula,gnumDF f=c∧Nonempty (HilbertPA f):=by
  obtain ⟨u,v,w,hu,hs,hc⟩:=h
  obtain ⟨t,ht,⟨hct⟩⟩:=guard_standard_closed u hu
  rw [←ht] at hs
  obtain ⟨f,hf,hi⟩:=subForm_standard t v w hs
  refine ⟨.imp (dallBelow t (.neg f)) (.neg (dexBelow t f)),?_,actual_bounded_dual f t⟩
  rw [←impM_std,hc,←ht,←hf,←boundedAll_standard t (.neg f) hct,←boundedNegEx_standard t f hct]
  rfl

#print axioms boundedNegEx_standard
#print axioms boundedDual_model
#print axioms boundedDual_standard
end ATG.PAResearch.L2757
