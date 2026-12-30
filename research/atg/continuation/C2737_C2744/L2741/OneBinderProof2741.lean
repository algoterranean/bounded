import QuantStandard2741
namespace ATG.PAResearch.L2741
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2589
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem quant_direct_leaf {c:A.α}(h:QuantNewLeafRel A P c):QuantProvRel A P c:=by
  obtain ⟨a,b,he⟩:=(expanded_beta A C).singleton c
  have hbeta:betaM A P a b A.zero=c:=he
  refine ⟨A.zero,a,b,?_,hbeta⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact Or.inl (hbeta ▸ h)

theorem quant_direct {w u v c:A.α}(hw:TermGuard A P w)(hs:SubFormGuard A P w u v)
    (hc:c∈quantLeavesM A u v):QuantProvRel A P c:=
  quant_direct_leaf A P (Or.inr ⟨w,u,v,hw,hs,hc⟩)

theorem exists_true_synthesis (ρ σ:A.Env)(hσ:∀i,NumRel A P (ρ i) (σ i))
    {p:DFormula}(f:QF p)(h:feval A ρ (.ex p)):
    QuantProvRel A P (exCodeM A (qfCodeM A (push A.zero σ) f)):=by
  obtain ⟨x,hx⟩:=h
  obtain ⟨w,hw,_⟩:=numRel_total A P x
  have henv:∀i,NumRel A P (push x ρ i) (push w σ i):=by
    intro i;cases i with
    | zero=>exact hw
    | succ i=>exact hσ i
  have hp:=propProv_embeds A P ((qf_proof A P (push x ρ) (push w σ) henv f).1 hx)
  have hs:=fixedQF_subGuard A P σ (fun i=>numeral_guard A P (hσ i)) w f
  have hi:=quant_direct A P (numeral_guard A P hw) hs
    (c:=impM A (qfCodeM A (push w σ) f) (exCodeM A (qfCodeM A (push A.zero σ) f)))
    (by simp [quantLeavesM])
  exact quant_provRel_MP A P hi hp

theorem forall_false_synthesis (ρ σ:A.Env)(hσ:∀i,NumRel A P (ρ i) (σ i))
    {p:DFormula}(f:QF p)(h:¬feval A ρ (.all p)):
    QuantProvRel A P (negM A (allM A (qfCodeM A (push A.zero σ) f))):=by
  classical
  have hex:∃x,¬feval A (push x ρ) p:=by
    by_contra hn
    apply h
    intro x
    exact Classical.byContradiction (fun hnx=>hn ⟨x,hnx⟩)
  obtain ⟨x,hx⟩:=hex
  obtain ⟨w,hw,_⟩:=numRel_total A P x
  have henv:∀i,NumRel A P (push x ρ i) (push w σ i):=by
    intro i;cases i with
    | zero=>exact hw
    | succ i=>exact hσ i
  have hp:=propProv_embeds A P ((qf_proof A P (push x ρ) (push w σ) henv f).2 hx)
  have hs:=fixedQF_subGuard A P σ (fun i=>numeral_guard A P (hσ i)) w f
  have hi:=quant_direct A P (numeral_guard A P hw) hs
    (c:=impM A (negM A (qfCodeM A (push w σ) f)) (negM A (allM A (qfCodeM A (push A.zero σ) f))))
    (by simp [quantLeavesM])
  exact quant_provRel_MP A P hi hp

#print axioms quant_direct
#print axioms exists_true_synthesis
#print axioms forall_false_synthesis
end ATG.PAResearch.L2741
