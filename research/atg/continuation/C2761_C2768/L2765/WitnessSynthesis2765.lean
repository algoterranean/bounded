import WitnessStandard2765
namespace ATG.PAResearch.L2765
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2725 ATG.PAResearch.L2733 ATG.PAResearch.L2741
open ATG.PAResearch.L2749 ATG.PAResearch.L2757
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

-- x<k implies an actual internal proof of its closed numeral inequality,
-- using the original witnessed dlt encoding, not a separate order atom.
def ltWitnessBody:DFormula:=.eq (.add (.var 1) (.succ (.var 0))) (.var 2)
def ltWitnessQF:QF ltWitnessBody:=.atom _ _
theorem lt_closed_proof {x k w u:A.α}(hw:NumRel A P x w)(hu:NumRel A P k u)(h:ltP A x k):
    QuantProvRel A P (ltClosedM A w u):=by
  let ρ:A.Env:=fun i=>if i=0 then x else k
  let σ:A.Env:=fun i=>if i=0 then w else u
  have hσ:∀i,NumRel A P (ρ i) (σ i):=by
    intro i;unfold ρ σ;split <;> assumption
  obtain ⟨d,hd⟩:=h
  have he:feval A ρ (.ex ltWitnessBody):=⟨d,hd⟩
  exact exists_true_synthesis A P ρ σ hσ ltWitnessQF he

theorem witness_direct_leaf {c:A.α}(h:WitnessNewLeafRel A P c):WitnessProvRel A P c:=by
  obtain ⟨a,b,he⟩:=(expanded_beta A C).singleton c
  have hbeta:betaM A P a b A.zero=c:=he
  refine ⟨A.zero,a,b,?_,hbeta⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact Or.inl (hbeta ▸ h)
theorem quant_to_witness {c:A.α}(h:QuantProvRel A P c):WitnessProvRel A P c:=
  dualProv_embeds A P (boundProv_embeds A P (quantProv_embeds A P h))
theorem prop_to_witness {c:A.α}(h:PropProvRel A P c):WitnessProvRel A P c:=
  quant_to_witness A P (propProv_embeds A P h)

theorem bounded_exists_true (ρ σ:A.Env)(hσ:∀i,NumRel A P (ρ i) (σ i))
    (k u:A.α){p:DFormula}(f:QF p)(hu:NumRel A P k u)
    (h:∃i,ltP A i k∧feval A (push i ρ) p):
    WitnessProvRel A P (boundedExM A u (qfCodeM A (push A.zero σ) f)):=by
  obtain ⟨x,hx,hf⟩:=h
  obtain ⟨w,hw,_⟩:=numRel_total A P x
  have hlt:=quant_to_witness A P (lt_closed_proof A P hw hu hx)
  have henv:∀i,NumRel A P (push x ρ i) (push w σ i):=by
    intro i;cases i with
    | zero=>exact hw
    | succ i=>exact hσ i
  have hp:=prop_to_witness A P ((qf_proof A P (push x ρ) (push w σ) henv f).1 hf)
  have hs:=fixedQF_subGuard A P σ (fun i=>numeral_guard A P (hσ i)) w f
  have hleaf:WitnessProvRel A P (impM A (ltClosedM A w u)
      (impM A (qfCodeM A (push w σ) f) (boundedExM A u (qfCodeM A (push A.zero σ) f)))):=
    witness_direct_leaf A P (Or.inr ⟨w,u,_,_,numeral_guard A P hw,numeral_guard A P hu,hs,by simp [witnessLeavesM]⟩)
  exact witness_provRel_MP A P (witness_provRel_MP A P hleaf hlt) hp

theorem bounded_all_false (ρ σ:A.Env)(hσ:∀i,NumRel A P (ρ i) (σ i))
    (k u:A.α){p:DFormula}(f:QF p)(hu:NumRel A P k u)
    (h:¬∀i,ltP A i k→feval A (push i ρ) p):
    WitnessProvRel A P (negM A (boundedAllM A u (qfCodeM A (push A.zero σ) f))):=by
  classical
  have hex:∃i,ltP A i k∧¬feval A (push i ρ) p:=by
    by_contra hn
    apply h
    intro i hi
    exact Classical.byContradiction (fun hp=>hn ⟨i,hi,hp⟩)
  obtain ⟨x,hx,hf⟩:=hex
  obtain ⟨w,hw,_⟩:=numRel_total A P x
  have hlt:=quant_to_witness A P (lt_closed_proof A P hw hu hx)
  have henv:∀i,NumRel A P (push x ρ i) (push w σ i):=by
    intro i;cases i with
    | zero=>exact hw
    | succ i=>exact hσ i
  have hp:=prop_to_witness A P ((qf_proof A P (push x ρ) (push w σ) henv f).2 hf)
  have hs:=fixedQF_subGuard A P σ (fun i=>numeral_guard A P (hσ i)) w f
  have hleaf:WitnessProvRel A P (impM A (ltClosedM A w u)
      (impM A (negM A (qfCodeM A (push w σ) f)) (negM A (boundedAllM A u (qfCodeM A (push A.zero σ) f))))):=
    witness_direct_leaf A P (Or.inr ⟨w,u,_,_,numeral_guard A P hw,numeral_guard A P hu,hs,by simp [witnessLeavesM]⟩)
  exact witness_provRel_MP A P (witness_provRel_MP A P hleaf hlt) hp

#print axioms lt_closed_proof
#print axioms bounded_exists_true
#print axioms bounded_all_false
end ATG.PAResearch.L2765
