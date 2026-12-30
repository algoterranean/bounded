import OrderFormation2781
import OrderSynthesis2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773 PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem order_leaf {s t c:A.α}(hs:TermGuard A P s)(ht:TermGuard A P t)(hc:c∈orderLeavesM A s t):
    OrderProvRel A P c:=order_direct_leaf A P (Or.inr ⟨s,t,hs,ht,hc⟩)

noncomputable def negLtStateD:DFormula:=.all (.imp (numeralAt (.var 1) (.var 0))
  (.imp (.neg (dlt (.var 2) (.var 1))) (orderProvAt (negT (ltClosedT (.var 3) (.var 0))))))

theorem negLtState_model (ρ:A.Env)(x k s:A.α):
    feval A (push k (push x (push s ρ))) negLtStateD↔
    ∀u,NumRel A P k u→¬ltP A x k→OrderProvRel A P (negM A (ltClosedM A s u)):=by
  change (∀u,feval A (push u (push k (push x (push s ρ)))) (numeralAt (.var 1) (.var 0))→
    ¬feval A (push u (push k (push x (push s ρ)))) (dlt (.var 2) (.var 1))→
    feval A (push u (push k (push x (push s ρ)))) (orderProvAt (negT (ltClosedT (.var 3) (.var 0)))))↔_
  rw [show (∀u,feval A (push u (push k (push x (push s ρ)))) (numeralAt (.var 1) (.var 0))→
    ¬feval A (push u (push k (push x (push s ρ)))) (dlt (.var 2) (.var 1))→
    feval A (push u (push k (push x (push s ρ)))) (orderProvAt (negT (ltClosedT (.var 3) (.var 0))))) =
    (∀u,NumRel A P k u→¬ltP A x k→OrderProvRel A P (negM A (ltClosedM A s u))) from by
      apply propext; simp only [numeralAt_model A P,orderProvAt_model A P,dlt_eval_pure A];rfl]

theorem numeral_not_lt {x k s u:A.α}(hs:NumRel A P x s)(hu:NumRel A P k u)(h:¬ltP A x k):
    OrderProvRel A P (negM A (ltClosedM A s u)):=by
  let ρ:A.Env:=fun _=>A.zero
  have hx (j:A.α):feval A (push j (push x (push s ρ))) negLtStateD↔
    ∀v,NumRel A P j v→¬ltP A x j→OrderProvRel A P (negM A (ltClosedM A s v)):=
    negLtState_model A P ρ x j s
  have gs:=numeral_guard A P hs
  have hb:feval A (push A.zero (push x (push s ρ))) negLtStateD:=by
    apply (hx _).mpr
    intro v hv _
    rw [(numRel_zero A P v).mp hv]
    exact order_leaf A P gs (guard_zero A P) (by exact List.mem_cons_self)
  have hstep (j:A.α)(hj:feval A (push j (push x (push s ρ))) negLtStateD):
      feval A (push (A.succ j) (push x (push s ρ))) negLtStateD:=by
    apply (hx _).mpr
    intro v hv hn
    obtain ⟨w,hw,he⟩:=(numRel_succ A P j v).mp hv
    have gw:=numeral_guard A P hw
    have hpre:¬ltP A x j:=fun hl=>hn (lt_trans A C _ _ _ hl (lt_self_succ A C j))
    have hneq:x≠j:=fun he=>hn (he ▸ lt_self_succ A C j)
    have hp:OrderProvRel A P (negM A (ltClosedM A s w)):=(hx _).mp hj w hw hpre
    let ρ':A.Env:=push x (push j (fun _=>x))
    let σ':A.Env:=push s (push w (fun _=>s))
    have hpair:∀i,NumRel A P (ρ' i) (σ' i):=by
      intro i;cases i with
      | zero=>exact hs
      | succ i=>cases i with
        | zero=>exact hw
        | succ i=>exact hs
    have hq:OrderProvRel A P (negM A (eqCodeM A s w)):=
      subProv_embeds A P (generalProv_embeds A P (atomicOld A P
        (instantiated_eq_false A P ρ' σ' hpair (.var 0) (.var 1) hneq)))
    have hc:OrderProvRel A P (negM A (impM A (negM A (ltClosedM A s w)) (eqCodeM A s w))):=
      order_impFalse A P (ltGuard A P gs gw) (eqGuard A P gs gw) hp hq
    have hleaf:OrderProvRel A P (impM A (ltClosedM A s (succCodeM A w))
      (impM A (negM A (ltClosedM A s w)) (eqCodeM A s w))):=
      order_leaf A P gs gw (by simp [orderLeavesM])
    rw [he]
    exact order_provRel_MP A P (order_provRel_Contra A P hleaf) hc
  exact (hx _).mp (P.2 negLtStateD (push x (push s ρ)) hb hstep k) u hu h

theorem numeral_lt {x k s u:A.α}(hs:NumRel A P x s)(hu:NumRel A P k u)(h:ltP A x k):
    OrderProvRel A P (ltClosedM A s u):=oldQuantOrder A P _ (lt_closed_proof A P hs hu h)

theorem numeral_le {x k s u:A.α}(hs:NumRel A P x s)(hu:NumRel A P k u)(h:leP A x k):
    OrderProvRel A P (leClosedM A s u):=by
  have hu':NumRel A P (A.succ k) (succCodeM A u):=(numRel_succ A P k _).mpr ⟨u,hu,rfl⟩
  have hp:=numeral_lt A P hs hu' ((lt_succ_le A C _ _).mpr h)
  exact order_provRel_MP A P (order_leaf A P (numeral_guard A P hs) (numeral_guard A P hu)
    (by simp [orderLeavesM])) hp

theorem numeral_not_le {x k s u:A.α}(hs:NumRel A P x s)(hu:NumRel A P k u)(h:¬leP A x k):
    OrderProvRel A P (negM A (leClosedM A s u)):=by
  have hu':NumRel A P (A.succ k) (succCodeM A u):=(numRel_succ A P k _).mpr ⟨u,hu,rfl⟩
  have hp:=numeral_not_lt A P hs hu' (fun hl=>h ((lt_succ_le A C _ _).mp hl))
  exact order_provRel_MP A P (order_provRel_Contra A P (order_leaf A P (numeral_guard A P hs) (numeral_guard A P hu)
    (by simp [orderLeavesM]))) hp

#print axioms numeral_lt
#print axioms numeral_le
#print axioms numeral_not_le
#print axioms negLtState_model
#print axioms numeral_not_lt
end ATG.PAResearch.L2781
