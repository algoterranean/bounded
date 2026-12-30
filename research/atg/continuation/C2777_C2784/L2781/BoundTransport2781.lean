import BoundFormation2781
import SubSynthesis2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773 PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)

theorem sub_context (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(s t:A.α)
    (hs:TermGuard A P s)(ht:TermGuard A P t)(p:DFormula)
    (he:SubProvRel A P (eqCodeM A s t))
    (hp:SubProvRel A P (formM A (push s σ) 0 p)):
    SubProvRel A P (formM A (push t σ) 0 p):=
  sub_provRel_MP A P (sub_provRel_MP A P (sub_direct_leaf A P
    (Or.inr (genEqSub_context A P σ hσ s t hs ht p))) he) hp

theorem normal_bound_eq (ρ σ:A.Env)(h:∀i,NumRel A P (ρ i) (σ i))(t:PATerm)(u:A.α)
    (hu:NumRel A P (teval A ρ t) u):
    SubProvRel A P (eqCodeM A u (formTermM A σ 0 t)):=by
  rw [formTerm_zero]
  exact generalProv_embeds A P (atomicOld A P (eq_sym A P (instantiated_guard A P ρ σ h t)
      (numeral_guard A P hu) (instantiated_eval A P ρ σ h t u hu)))

include P in
theorem all_context (σ:A.Env)(s:A.α)(p:DFormula):
  formM A (push s σ) 0 (dallBelow (.var 0) (shiftedBody p))=boundedAllM A s (formM A σ 1 p):=by
  rw [form_dall A P,form_shifted];rfl
include P in
theorem ex_context (σ:A.Env)(s:A.α)(p:DFormula):
  formM A (push s σ) 0 (dexBelow (.var 0) (shiftedBody p))=boundedExM A s (formM A σ 1 p):=by
  rw [form_dex A P,form_shifted];rfl

theorem transfer_boundAll (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(s t:A.α)
    (hs:TermGuard A P s)(ht:TermGuard A P t)(p:DFormula)
    (he:SubProvRel A P (eqCodeM A s t))(hp:SubProvRel A P (boundedAllM A s (formM A σ 1 p))):
    SubProvRel A P (boundedAllM A t (formM A σ 1 p)):=by
  rw [←all_context A P] at hp ⊢
  exact sub_context A P σ hσ s t hs ht _ he hp
theorem transfer_boundEx (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(s t:A.α)
    (hs:TermGuard A P s)(ht:TermGuard A P t)(p:DFormula)
    (he:SubProvRel A P (eqCodeM A s t))(hp:SubProvRel A P (boundedExM A s (formM A σ 1 p))):
    SubProvRel A P (boundedExM A t (formM A σ 1 p)):=by
  rw [←ex_context A P] at hp ⊢
  exact sub_context A P σ hσ s t hs ht _ he hp
theorem transfer_negAll (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(s t:A.α)
    (hs:TermGuard A P s)(ht:TermGuard A P t)(p:DFormula)
    (he:SubProvRel A P (eqCodeM A s t))(hp:SubProvRel A P (negM A (boundedAllM A s (formM A σ 1 p)))):
    SubProvRel A P (negM A (boundedAllM A t (formM A σ 1 p))):=by
  rw [←all_context A P] at hp ⊢
  exact sub_context A P σ hσ s t hs ht (.neg (dallBelow (.var 0) (shiftedBody p))) he hp
theorem transfer_negEx (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(s t:A.α)
    (hs:TermGuard A P s)(ht:TermGuard A P t)(p:DFormula)
    (he:SubProvRel A P (eqCodeM A s t))(hp:SubProvRel A P (negM A (boundedExM A s (formM A σ 1 p)))):
    SubProvRel A P (negM A (boundedExM A t (formM A σ 1 p))):=by
  rw [←ex_context A P] at hp ⊢
  exact sub_context A P σ hσ s t hs ht (.neg (dexBelow (.var 0) (shiftedBody p))) he hp

#print axioms sub_context
#print axioms normal_bound_eq
#print axioms transfer_boundAll
#print axioms transfer_boundEx
#print axioms transfer_negAll
#print axioms transfer_negEx
end ATG.PAResearch.L2781
