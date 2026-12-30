import GeneralStandard2773
namespace ATG.PAResearch.L2773
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757 ATG.PAResearch.L2765
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem general_direct_leaf {c:A.α}(h:GeneralNewLeafRel A P c):GeneralProvRel A P c:=by
  obtain ⟨a,b,he⟩:=(expanded_beta A C).singleton c
  have hb:betaM A P a b A.zero=c:=he
  refine ⟨A.zero,a,b,?_,hb⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact Or.inl (hb ▸ h)
theorem gProp {u v c:A.α}(hu:AnyFormGuard A P u)(hv:AnyFormGuard A P v)(hc:c∈propProofLeavesM A u v):
    GeneralProvRel A P c:=general_direct_leaf A P (Or.inr (Or.inl ⟨u,v,hu,hv,hc⟩))
theorem gQuant {w f g c:A.α}(hw:TermGuard A P w)(hs:DepthFormGuard A P A.zero w f g)(hc:c∈genQuantCodesM A w f g):
    GeneralProvRel A P c:=general_direct_leaf A P (Or.inr (Or.inr (Or.inl ⟨w,f,g,hw,hs,hc⟩)))
theorem gWitness {w t f g c:A.α}(hw:TermGuard A P w)(ht:TermGuard A P t)(hs:DepthFormGuard A P A.zero w f g)
    (hc:c∈witnessLeavesM A w t f g):GeneralProvRel A P c:=
  general_direct_leaf A P (Or.inr (Or.inr (Or.inr ⟨w,t,f,g,hw,ht,hs,hc⟩)))

theorem formGuard (σ:A.Env)(hs:∀i,TermGuard A P (σ i))(p:DFormula):
    AnyFormGuard A P (formM A σ 0 p):=
  ⟨_,form_same A P σ hs 0 (zeroCodeM A) p⟩
theorem general_dni {u:A.α}(hu:AnyFormGuard A P u)(h:GeneralProvRel A P u):GeneralProvRel A P (negM A (negM A u)):=
  general_provRel_MP A P (gProp A P hu hu (by simp [propProofLeavesM])) h
theorem general_impR {u v:A.α}(hu:AnyFormGuard A P u)(hv:AnyFormGuard A P v)(h:GeneralProvRel A P v):GeneralProvRel A P (impM A u v):=
  general_provRel_MP A P (gProp A P hu hv (by simp [propProofLeavesM])) h
theorem general_impL {u v:A.α}(hu:AnyFormGuard A P u)(hv:AnyFormGuard A P v)(h:GeneralProvRel A P (negM A u)):GeneralProvRel A P (impM A u v):=
  general_provRel_MP A P (gProp A P hu hv (by simp [propProofLeavesM])) h
theorem general_impFalse {u v:A.α}(hu:AnyFormGuard A P u)(hv:AnyFormGuard A P v)
    (h:GeneralProvRel A P u)(h':GeneralProvRel A P (negM A v)):GeneralProvRel A P (negM A (impM A u v)):=
  general_provRel_MP A P (general_provRel_MP A P (gProp A P hu hv (by simp [propProofLeavesM])) h) h'
theorem genDexPos {w t f g:A.α}(hw:TermGuard A P w)(ht:TermGuard A P t)(hs:DepthFormGuard A P A.zero w f g)
    (hlt:GeneralProvRel A P (ltClosedM A w t))(hp:GeneralProvRel A P g):GeneralProvRel A P (boundedExM A t f):=
  general_provRel_MP A P (general_provRel_MP A P (gWitness A P hw ht hs (by simp [witnessLeavesM])) hlt) hp
theorem genDallNeg {w t f g:A.α}(hw:TermGuard A P w)(ht:TermGuard A P t)(hs:DepthFormGuard A P A.zero w f g)
    (hlt:GeneralProvRel A P (ltClosedM A w t))(hp:GeneralProvRel A P (negM A g)):GeneralProvRel A P (negM A (boundedAllM A t f)):=
  general_provRel_MP A P (general_provRel_MP A P (gWitness A P hw ht hs (by simp [witnessLeavesM])) hlt) hp

theorem oldQuant (c:A.α)(h:QuantProvRel A P c):GeneralProvRel A P c:=
  witnessProv_embeds A P (quant_to_witness A P h)

-- A literal induction state with the SAME final general proof predicate
-- in its row proof premise and bounded conclusion. Fixed arbitrary body.
def growRowCode (p:DFormula):PATerm:=formT (fun i=>.var i) 0 p
theorem growRow_eval (σ:A.Env)(w:A.α)(p:DFormula):
    teval A (push w σ) (growRowCode p)=formM A (push w σ) 0 p:=by
  rw [growRowCode,form_eval];rfl

noncomputable def growRowsD (p:DFormula):DFormula:=dallBelow (.var 0)
  (.ex (dand (numeralAt (.var 1) (.var 0)) (generalProvAt (substT proofQMap (growRowCode p)))))
def GrowRows (σ:A.Env)(k:A.α)(p:DFormula):Prop:=∀i,ltP A i k→
  ∃u,NumRel A P i u∧GeneralProvRel A P (formM A (push u σ) 0 p)
theorem growRows_model (σ:A.Env)(k:A.α)(p:DFormula):feval A (push k σ) (growRowsD p)↔GrowRows A P σ k p:=by
  rw [growRowsD,pure_dall A P]
  change (∀i,ltP A i k→∃u,feval A (push u (push i (push k σ))) (dand _ _))↔_
  simp only [Arithmetic.dand_eval,numeralAt_model A P,generalProvAt_model A P,rowQ_eval,growRow_eval]
  rfl

def growBodyMap:TS:=fun i=>.var (i+2)
theorem growBody_eval (σ:A.Env)(k u:A.α)(p:DFormula):
    teval A (push u (push k σ)) (formT growBodyMap 1 p)=formM A σ 1 p:=by
  rw [form_eval]
  congr 1

noncomputable def growStateD (p:DFormula):DFormula:=.imp (growRowsD p) (.all
  (.imp (numeralAt (.var 1) (.var 0)) (generalProvAt (boundedAllT (.var 0) (formT growBodyMap 1 p)))))
theorem growState_model (σ:A.Env)(k:A.α)(p:DFormula):feval A (push k σ) (growStateD p)↔
    (GrowRows A P σ k p→∀u,NumRel A P k u→GeneralProvRel A P (boundedAllM A u (formM A σ 1 p))):=by
  change (feval A (push k σ) (growRowsD p)→∀u,feval A (push u (push k σ)) (numeralAt (.var 1) (.var 0))→
    feval A (push u (push k σ)) (generalProvAt (boundedAllT (.var 0) (formT growBodyMap 1 p))))↔_
  simp only [growRows_model A P,numeralAt_model A P,generalProvAt_model A P,boundedAll_eval,growBody_eval]
  rfl

theorem general_all (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(k u:A.α)(p:DFormula)(hu:NumRel A P k u)
    (h:GrowRows A P σ k p):GeneralProvRel A P (boundedAllM A u (formM A σ 1 p)):=by
  have hx (z:A.α):feval A (push z σ) (growStateD p)↔
    (GrowRows A P σ z p→∀u,NumRel A P z u→GeneralProvRel A P (boundedAllM A u (formM A σ 1 p))):=growState_model A P σ z p
  have hb:feval A (push A.zero σ) (growStateD p):=by
    apply (hx _).mpr
    intro _ u hu
    rw [(numRel_zero A P u).mp hu]
    exact gQuant A P (guard_zero A P) (form_sub A P σ hσ 0 (zeroCodeM A) p) (by simp [genQuantCodesM,boundedLeavesM,zeroCodeM])
  have hs (z:A.α)(hz:feval A (push z σ) (growStateD p)):feval A (push (A.succ z) σ) (growStateD p):=by
    apply (hx _).mpr
    intro hrows u hu
    obtain ⟨w,hw,he⟩:=(numRel_succ A P z u).mp hu
    have hpre:GrowRows A P σ z p:=fun i hi=>hrows i (lt_trans A C _ _ _ hi (lt_self_succ A C z))
    have old:GeneralProvRel A P (boundedAllM A w (formM A σ 1 p)):=(hx _).mp hz hpre w hw
    obtain ⟨v,hv,hp⟩:=hrows z (lt_self_succ A C z)
    rw [numRel_same A P hv hw] at hp
    have hstep:GeneralProvRel A P (impM A (boundedAllM A w (formM A σ 1 p))
      (impM A (formM A (push w σ) 0 p) (boundedAllM A (succCodeM A w) (formM A σ 1 p)))):=
      gQuant A P (numeral_guard A P hw) (form_sub A P σ hσ 0 w p) (by simp [genQuantCodesM,boundedLeavesM,zeroCodeM])
    rw [he]
    exact general_provRel_MP A P (general_provRel_MP A P hstep old) hp
  exact (hx _).mp (P.2 (growStateD p) σ hb hs k) h u hu

theorem general_negEx (σ:A.Env)(hσ:∀i,TermGuard A P (σ i))(k u:A.α)(p:DFormula)(hu:NumRel A P k u)
    (h:GrowRows A P σ k (.neg p)):GeneralProvRel A P (boundedNegExM A u (formM A σ 1 p)):=by
  have hp:=general_all A P σ hσ k u (.neg p) hu h
  have hleaf:GeneralProvRel A P (boundedDualM A u (formM A σ 1 p)):=
    gQuant A P (numeral_guard A P hu) (form_sub A P σ hσ 0 u p) (by simp [genQuantCodesM])
  exact general_provRel_MP A P hleaf hp

#print axioms formGuard
#print axioms genDexPos
#print axioms genDallNeg
#print axioms growState_model
#print axioms general_all
#print axioms general_negEx
end ATG.PAResearch.L2773
