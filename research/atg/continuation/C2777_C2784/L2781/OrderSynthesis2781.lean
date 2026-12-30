import OrderStandard2781
namespace ATG.PAResearch.L2781
open ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem order_direct_leaf {c:A.α}(h:OrderNewLeafRel A P c):OrderProvRel A P c:=by
  obtain ⟨a,b,he⟩:=(expanded_beta A C).singleton c
  have hb:betaM A P a b A.zero=c:=he
  refine ⟨A.zero,a,b,?_,hb⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact Or.inl (hb ▸ h)
theorem gPropOrder {u v c:A.α}(hu:AnyFormGuard A P u)(hv:AnyFormGuard A P v)(hc:c∈propProofLeavesM A u v):
    OrderProvRel A P c:=order_direct_leaf A P (Or.inl (Or.inl (Or.inr (Or.inl ⟨u,v,hu,hv,hc⟩))))
theorem gQuantOrder {w f g c:A.α}(hw:TermGuard A P w)(hs:DepthFormGuard A P A.zero w f g)(hc:c∈genQuantCodesM A w f g):
    OrderProvRel A P c:=order_direct_leaf A P (Or.inl (Or.inl (Or.inr (Or.inr (Or.inl ⟨w,f,g,hw,hs,hc⟩)))))
theorem gWitnessOrder {w t f g c:A.α}(hw:TermGuard A P w)(ht:TermGuard A P t)(hs:DepthFormGuard A P A.zero w f g)
    (hc:c∈witnessLeavesM A w t f g):OrderProvRel A P c:=
  order_direct_leaf A P (Or.inl (Or.inl (Or.inr (Or.inr (Or.inr ⟨w,t,f,g,hw,ht,hs,hc⟩)))))

theorem formGuardOrder (σ:A.Env)(hs:∀i,TermGuard A P (σ i))(p:DFormula):
    AnyFormGuard A P (formM A σ 0 p):=
  ⟨_,form_same A P σ hs 0 (zeroCodeM A) p⟩
theorem order_dni {u:A.α}(hu:AnyFormGuard A P u)(h:OrderProvRel A P u):OrderProvRel A P (negM A (negM A u)):=
  order_provRel_MP A P (gPropOrder A P hu hu (by simp [propProofLeavesM])) h
theorem order_impR {u v:A.α}(hu:AnyFormGuard A P u)(hv:AnyFormGuard A P v)(h:OrderProvRel A P v):OrderProvRel A P (impM A u v):=
  order_provRel_MP A P (gPropOrder A P hu hv (by simp [propProofLeavesM])) h
theorem order_impL {u v:A.α}(hu:AnyFormGuard A P u)(hv:AnyFormGuard A P v)(h:OrderProvRel A P (negM A u)):OrderProvRel A P (impM A u v):=
  order_provRel_MP A P (gPropOrder A P hu hv (by simp [propProofLeavesM])) h
theorem order_impFalse {u v:A.α}(hu:AnyFormGuard A P u)(hv:AnyFormGuard A P v)
    (h:OrderProvRel A P u)(h':OrderProvRel A P (negM A v)):OrderProvRel A P (negM A (impM A u v)):=
  order_provRel_MP A P (order_provRel_MP A P (gPropOrder A P hu hv (by simp [propProofLeavesM])) h) h'
theorem genDexPosOrder {w t f g:A.α}(hw:TermGuard A P w)(ht:TermGuard A P t)(hs:DepthFormGuard A P A.zero w f g)
    (hlt:OrderProvRel A P (ltClosedM A w t))(hp:OrderProvRel A P g):OrderProvRel A P (boundedExM A t f):=
  order_provRel_MP A P (order_provRel_MP A P (gWitnessOrder A P hw ht hs (by simp [witnessLeavesM])) hlt) hp
theorem genDallNegOrder {w t f g:A.α}(hw:TermGuard A P w)(ht:TermGuard A P t)(hs:DepthFormGuard A P A.zero w f g)
    (hlt:OrderProvRel A P (ltClosedM A w t))(hp:OrderProvRel A P (negM A g)):OrderProvRel A P (negM A (boundedAllM A t f)):=
  order_provRel_MP A P (order_provRel_MP A P (gWitnessOrder A P hw ht hs (by simp [witnessLeavesM])) hlt) hp

theorem oldQuantOrder (c:A.α)(h:QuantProvRel A P c):OrderProvRel A P c:=
  subProv_embeds A P (ATG.PAResearch.L2781.oldQuant A P c h)

-- A literal induction state with the SAME final sub proof predicate
-- in its row proof premise and bounded conclusion. Fixed arbitrary body.
def growRowCodeOrder (p:DFormula):PATerm:=formT (fun i=>.var i) 0 p
theorem growRow_evalOrder (σ:A.Env)(w:A.α)(p:DFormula):
    teval A (push w σ) (growRowCodeOrder p)=formM A (push w σ) 0 p:=by
  rw [growRowCodeOrder,form_eval];rfl

noncomputable def growRowsDOrder (p:DFormula):DFormula:=dallBelow (.var 0)
  (.ex (dand (numeralAt (.var 1) (.var 0)) (orderProvAt (substT proofQMap (growRowCodeOrder p)))))
def GrowRowsOrder (σ:A.Env)(k:A.α)(p:DFormula):Prop:=∀i,ltP A i k→
  ∃u,NumRel A P i u∧OrderProvRel A P (formM A (push u σ) 0 p)
theorem growRows_modelOrder (σ:A.Env)(k:A.α)(p:DFormula):feval A (push k σ) (growRowsDOrder p)↔GrowRowsOrder A P σ k p:=by
  rw [growRowsDOrder,pure_dall A P]
  change (∀i,ltP A i k→∃u,feval A (push u (push i (push k σ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,numeralAt_model A P,orderProvAt_model A P,rowQ_eval,growRow_evalOrder]
  rfl

def growBodyMapOrder:TS:=fun i=>.var (i+2)
theorem growBody_evalOrder (σ:A.Env)(k u:A.α)(p:DFormula):
    teval A (push u (push k σ)) (formT growBodyMapOrder 1 p)=formM A σ 1 p:=by
  rw [form_eval]
  congr 1

noncomputable def growStateDOrder (p:DFormula):DFormula:=.imp (growRowsDOrder p) (.all
  (.imp (numeralAt (.var 1) (.var 0)) (orderProvAt (boundedAllT (.var 0) (formT growBodyMapOrder 1 p)))))
theorem growState_modelOrder (σ:A.Env)(k:A.α)(p:DFormula):feval A (push k σ) (growStateDOrder p)↔
    (GrowRowsOrder A P σ k p→∀u,NumRel A P k u→OrderProvRel A P (boundedAllM A u (formM A σ 1 p))):=by
  change (feval A (push k σ) (growRowsDOrder p)→∀u,feval A (push u (push k σ)) (numeralAt (.var 1) (.var 0))→
    feval A (push u (push k σ)) (orderProvAt (boundedAllT (.var 0) (formT growBodyMapOrder 1 p))))↔_
  simp only [growRows_modelOrder A P,numeralAt_model A P,orderProvAt_model A P,boundedAll_eval,growBody_evalOrder]
  rfl

theorem order_all (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(k u:A.α)(p:DFormula)(hu:NumRel A P k u)
    (h:GrowRowsOrder A P σ k p):OrderProvRel A P (boundedAllM A u (formM A σ 1 p)):=by
  have hx (z:A.α):feval A (push z σ) (growStateDOrder p)↔
    (GrowRowsOrder A P σ z p→∀u,NumRel A P z u→OrderProvRel A P (boundedAllM A u (formM A σ 1 p))):=growState_modelOrder A P σ z p
  have hb:feval A (push A.zero σ) (growStateDOrder p):=by
    apply (hx _).mpr
    intro _ u hu
    rw [(numRel_zero A P u).mp hu]
    exact gQuantOrder A P (guard_zero A P) (form_sub A P σ hσ 0 (zeroCodeM A) p) (by simp [genQuantCodesM,boundedLeavesM,zeroCodeM])
  have hs (z:A.α)(hz:feval A (push z σ) (growStateDOrder p)):feval A (push (A.succ z) σ) (growStateDOrder p):=by
    apply (hx _).mpr
    intro hrows u hu
    obtain ⟨w,hw,he⟩:=(numRel_succ A P z u).mp hu
    have hpre:GrowRowsOrder A P σ z p:=fun i hi=>hrows i (lt_trans A C _ _ _ hi (lt_self_succ A C z))
    have old:OrderProvRel A P (boundedAllM A w (formM A σ 1 p)):=(hx _).mp hz hpre w hw
    obtain ⟨v,hv,hp⟩:=hrows z (lt_self_succ A C z)
    rw [numRel_same A P hv hw] at hp
    have hstep:OrderProvRel A P (impM A (boundedAllM A w (formM A σ 1 p))
      (impM A (formM A (push w σ) 0 p) (boundedAllM A (succCodeM A w) (formM A σ 1 p)))):=
      gQuantOrder A P (numeral_guard A P hw) (form_sub A P σ hσ 0 w p) (by simp [genQuantCodesM,boundedLeavesM,zeroCodeM])
    rw [he]
    exact order_provRel_MP A P (order_provRel_MP A P hstep old) hp
  exact (hx _).mp (P.2 (growStateDOrder p) σ hb hs k) h u hu

theorem order_negEx (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(k u:A.α)(p:DFormula)(hu:NumRel A P k u)
    (h:GrowRowsOrder A P σ k (.neg p)):OrderProvRel A P (boundedNegExM A u (formM A σ 1 p)):=by
  have hp:=order_all A P σ hσ k u (.neg p) hu h
  have hleaf:OrderProvRel A P (boundedDualM A u (formM A σ 1 p)):=
    gQuantOrder A P (numeral_guard A P hu) (form_sub A P σ hσ 0 u p) (by simp [genQuantCodesM])
  exact order_provRel_MP A P hleaf hp

#print axioms formGuardOrder
#print axioms genDexPosOrder
#print axioms genDallNegOrder
#print axioms growState_modelOrder
#print axioms order_all
#print axioms order_negEx
end ATG.PAResearch.L2781
