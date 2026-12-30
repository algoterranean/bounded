import OrderBoundTransport2789
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773 PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 4000000
variable (A:Arithmetic.{0})(P:ModelsPA A)

theorem order_operand_transfer (lt neg:Bool) {u v s t:A.α}
    (hu:TermGuard A P u)(hv:TermGuard A P v)(hs:TermGuard A P s)(ht:TermGuard A P t)
    (he:OrderProvRel A P (eqCodeM A u s))(he':OrderProvRel A P (eqCodeM A v t))
    (hp:OrderProvRel A P (if neg then negM A (if lt then ltClosedM A u v else leClosedM A u v) else
      (if lt then ltClosedM A u v else leClosedM A u v))):
    OrderProvRel A P (if neg then negM A (if lt then ltClosedM A s t else leClosedM A s t)
      else (if lt then ltClosedM A s t else leClosedM A s t)):=by
  let σ:A.Env:=fun _=>v
  let τ:A.Env:=fun _=>s
  let f:DFormula:=if neg then .neg (if lt then dlt (.var 0) (.var 1) else dle (.var 0) (.var 1)) else
    (if lt then dlt (.var 0) (.var 1) else dle (.var 0) (.var 1))
  let g:DFormula:=if neg then .neg (if lt then dlt (.var 1) (.var 0) else dle (.var 1) (.var 0)) else
    (if lt then dlt (.var 1) (.var 0) else dle (.var 1) (.var 0))
  have hform (x:A.α):formM A (push x σ) 0 f =
      (if neg then negM A (if lt then ltClosedM A x v else leClosedM A x v) else
      (if lt then ltClosedM A x v else leClosedM A x v)):=by
    cases lt <;> cases neg <;> simp [f,σ,formM,form_lt A P,form_le A P,formTermM,push]
  have hform' (y:A.α):formM A (push y τ) 0 g =
      (if neg then negM A (if lt then ltClosedM A s y else leClosedM A s y) else
      (if lt then ltClosedM A s y else leClosedM A s y)):=by
    cases lt <;> cases neg <;> simp [g,τ,formM,form_lt A P,form_le A P,formTermM,push]
  have hp':OrderProvRel A P (formM A (push u σ) 0 f):=by rw [hform];exact hp
  have hm:=order_context A P σ (fun _=>hv) u s hu hs f he hp'
  rw [hform] at hm
  have hm':OrderProvRel A P (formM A (push v τ) 0 g):=by rw [hform'];exact hm
  have hq:=order_context A P τ (fun _=>hs) v t hv ht g he' hm'
  rwa [hform'] at hq

theorem arbitrary_order_proof (lt:Bool)(ρ σ:A.Env)(h:∀i,NumRel A P (ρ i) (σ i))(s t:PATerm):
    ((if lt then ltP A (teval A ρ s) (teval A ρ t) else leP A (teval A ρ s) (teval A ρ t))→
       OrderProvRel A P (if lt then ltClosedM A (formTermM A σ 0 s) (formTermM A σ 0 t) else
       leClosedM A (formTermM A σ 0 s) (formTermM A σ 0 t)))∧
    (¬(if lt then ltP A (teval A ρ s) (teval A ρ t) else leP A (teval A ρ s) (teval A ρ t))→
       OrderProvRel A P (negM A (if lt then ltClosedM A (formTermM A σ 0 s) (formTermM A σ 0 t) else
       leClosedM A (formTermM A σ 0 s) (formTermM A σ 0 t)))):=by
  obtain ⟨u,hu,_⟩:=numRel_total A P (teval A ρ s)
  obtain ⟨v,hv,_⟩:=numRel_total A P (teval A ρ t)
  have hs:TermGuard A P (formTermM A σ 0 s):=by rw [formTerm_zero];exact instantiated_guard A P ρ σ h s
  have ht:TermGuard A P (formTermM A σ 0 t):=by rw [formTerm_zero];exact instantiated_guard A P ρ σ h t
  have he:=normal_bound_order_eq A P ρ σ h s u hu
  have he':=normal_bound_order_eq A P ρ σ h t v hv
  refine ⟨?_,?_⟩
  · intro hp
    have hnum:OrderProvRel A P (if lt then ltClosedM A u v else leClosedM A u v):=by
      cases lt with
      | false=>exact numeral_le A P hu hv hp
      | true=>exact numeral_lt A P hu hv hp
    exact order_operand_transfer A P lt false (numeral_guard A P hu) (numeral_guard A P hv) hs ht he he' hnum
  · intro hp
    have hnum:OrderProvRel A P (negM A (if lt then ltClosedM A u v else leClosedM A u v)):=by
      cases lt with
      | false=>exact numeral_not_le A P hu hv hp
      | true=>exact numeral_not_lt A P hu hv hp
    exact order_operand_transfer A P lt true (numeral_guard A P hu) (numeral_guard A P hv) hs ht he he' hnum

#print axioms order_operand_transfer
#print axioms arbitrary_order_proof
end ATG.PAResearch.L2781
