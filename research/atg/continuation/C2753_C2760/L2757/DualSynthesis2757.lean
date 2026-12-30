import DualStandard2757
namespace ATG.PAResearch.L2757
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741 ATG.PAResearch.L2749
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem dual_direct_leaf {c:A.α}(h:DualNewLeafRel A P c):DualProvRel A P c:=by
  obtain ⟨a,b,he⟩:=(expanded_beta A C).singleton c
  have hbeta:betaM A P a b A.zero=c:=he
  refine ⟨A.zero,a,b,?_,hbeta⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact Or.inl (hbeta ▸ h)

theorem bounded_neg_ex_synthesis (ρ σ:A.Env)(hσ:∀i,NumRel A P (ρ i) (σ i))
    (k u:A.α){p:DFormula}(f:QF p)(hu:NumRel A P k u)
    (h:∀i,ltP A i k→¬feval A (push i ρ) p):
    DualProvRel A P (boundedNegExM A u (qfCodeM A (push A.zero σ) f)):=by
  have hall:=qf_bounded_all_true A P ρ σ hσ k u (QF.neg f) hu h
  have hp:DualProvRel A P (boundedAllM A u (negM A (qfCodeM A (push A.zero σ) f))):=
    boundProv_embeds A P hall
  have hs:=fixedQF_subGuard A P σ (fun i=>numeral_guard A P (hσ i)) u f
  have hleaf:DualProvRel A P (boundedDualM A u (qfCodeM A (push A.zero σ) f)):=
    dual_direct_leaf A P (Or.inr ⟨u,_,_,numeral_guard A P hu,hs,rfl⟩)
  exact dual_provRel_MP A P hleaf hp

#print axioms dual_direct_leaf
#print axioms bounded_neg_ex_synthesis
end ATG.PAResearch.L2757
