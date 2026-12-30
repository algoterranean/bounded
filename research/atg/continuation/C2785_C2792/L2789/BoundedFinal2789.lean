import NestedOrder2789
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open ATG.PAResearch.L2757 ATG.PAResearch.L2765 ATG.PAResearch.L2589 ATG.PAResearch.L2677
open Arithmetic (feval teval push)
set_option maxHeartbeats 4000000

theorem subst_under_lift_order (s:TS)(t:PATerm):
    substT (under s) (liftT t)=liftT (substT s t):=by
  induction t <;> simp_all [substT,under,liftT]

theorem subst_lt_order (s:TS)(t u:PATerm):
    substF s (dlt t u)=dlt (substT s t) (substT s u):=by
  simp [dlt,substF,substT,under,subst_under_lift_order]
theorem subst_le_order (s:TS)(t u:PATerm):
    substF s (dle t u)=dle (substT s t) (substT s u):=by
  simp [dle,substF,substT,under,subst_under_lift_order]

theorem subst_ex_order (s:TS)(t:PATerm)(p:DFormula):
    substF s (dexBelow t p)=dexBelow (substT s t) (substF (under s) p):=by
  simp [dexBelow,dand,substF,subst_lt_order,substT,under,subst_under_lift_order]
theorem subst_all_order (s:TS)(t:PATerm)(p:DFormula):
    substF s (dallBelow t p)=dallBelow (substT s t) (substF (under s) p):=by
  simp [dallBelow,substF,subst_ex_order]

noncomputable def border_subst {p:DFormula}(f:BOrder p)(s:TS):BOrder (substF s p):=by
  induction f generalizing s with
  | atom a b=>exact BOrder.atom (substT s a) (substT s b)
  | lt a b=>rw [subst_lt_order];exact BOrder.lt _ _
  | le a b=>rw [subst_le_order];exact BOrder.le _ _
  | neg f ih=>exact BOrder.neg (ih s)
  | imp f g ih jh=>exact BOrder.imp (ih s) (jh s)
  | all t f ih=>rw [subst_all_order];exact BOrder.all _ (ih (under s))
  | ex t f ih=>rw [subst_ex_order];exact BOrder.ex _ (ih (under s))

noncomputable def bounded_to_order {p:DFormula}(f:Bounded p):BOrder p:=by
  induction f with
  | eq s t=>exact BOrder.atom s t
  | lt s t=>exact BOrder.lt s t
  | le s t=>exact BOrder.le s t
  | neg f ih=>exact BOrder.neg ih
  | imp f g ih jh=>exact BOrder.imp ih jh
  | and f g ih jh=>exact BOrder.neg (BOrder.imp ih (BOrder.neg jh))
  | or f g ih jh=>exact BOrder.imp (BOrder.neg ih) jh
  | all t f ih=>exact BOrder.all t ih
  | ex t f ih=>exact BOrder.ex t ih
  | subst s f ih=>exact border_subst ih s

variable (A:Arithmetic.{0})(P:ModelsPA A)
theorem bounded_all_proof {p:DFormula}(f:Bounded p)(ρ σ:A.Env)
    (h:∀i,NumRel A P (ρ i) (σ i)):
    (feval A ρ p→OrderProvRel A P (formM A σ 0 p))∧
    (¬feval A ρ p→OrderProvRel A P (negM A (formM A σ 0 p))):=
  all_order_proof A P (bounded_to_order f) ρ σ h

noncomputable def finalTruthProofD (values codes:TS)(p:DFormula):DFormula:=
  let φ:=substF values p
  let c:=formT codes 0 p
  .imp (variableGuardD values codes (formulaFree 0 p))
    (dand (.imp φ (orderProvAt c)) (.imp (.neg φ) (orderProvAt (negT c))))

include P in
theorem bounded_truth_to_proof (ρ:A.Env)(values codes:TS){p:DFormula}(f:Bounded p):
    feval A ρ (finalTruthProofD values codes p):=by
  change feval A ρ (variableGuardD values codes (formulaFree 0 p))→feval A ρ (dand _ _)
  rw [variableGuard_model A P,Arithmetic.dand_eval]
  intro h
  let env:=Arithmetic.envT A ρ values
  let σ:=Arithmetic.envT A ρ codes
  obtain ⟨τ,hτ,hcon⟩:=complete_env A P env σ (formulaFree 0 p) h
  have hc:=form_congr A σ τ 0 p hcon
  change (feval A ρ (substF values p)→feval A ρ (orderProvAt (formT codes 0 p)))∧
    (¬feval A ρ (substF values p)→feval A ρ (orderProvAt (negT (formT codes 0 p))))
  rw [Arithmetic.substF_eval,orderProvAt_model A P,orderProvAt_model A P,form_eval,negT_eval,form_eval]
  change (feval A env p→OrderProvRel A P (formM A σ 0 p))∧
    (¬feval A env p→OrderProvRel A P (negM A (formM A σ 0 p)))
  rw [hc]
  exact bounded_all_proof A P f env τ hτ

#print axioms subst_under_lift_order
#print axioms subst_lt_order
#print axioms subst_le_order
#print axioms subst_ex_order
#print axioms subst_all_order
#print axioms border_subst
#print axioms bounded_to_order
#print axioms bounded_all_proof
#print axioms bounded_truth_to_proof
end ATG.PAResearch.L2781
