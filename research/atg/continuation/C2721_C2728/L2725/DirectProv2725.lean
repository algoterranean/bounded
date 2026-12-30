import NewStandard2725
namespace ATG.PAResearch.L2725
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2621
open ATG.PAResearch.L2701 ATG.PAResearch.L2717 ATG.PAResearch.L2589 ATG.PAResearch.L2709
open Arithmetic (feval teval push)
set_option maxHeartbeats 3000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P

theorem direct_leaf_prov {c:A.α}(h:NewLeafRel A P c):NewProvRel A P c:=by
  obtain ⟨a,b,he⟩:=(expanded_beta A C).singleton c
  have hbeta:betaM A P a b A.zero=c:=he
  refine ⟨A.zero,a,b,?_,hbeta⟩
  intro k hk
  have hk':k=A.zero:=le_antisymm A C _ _ hk (zero_le A C _)
  subst k
  exact Or.inl (hbeta ▸ h)

theorem direct_arith_prov {x y u v c:A.α}
    (hx:NumRel A P x u)(hy:NumRel A P y v)(hc:c∈arithCodesM A u v):
    NewProvRel A P c:=
  direct_leaf_prov A P (Or.inr ⟨x,y,u,v,hx,hy,hc⟩)

-- Actual reflexivity for a numeral of arbitrary carrier value, with a genuine
-- one-line coded derivation. This is stronger than numeralwise standard truth.
theorem internal_numeral_refl (x u:A.α)(hx:NumRel A P x u):
    NewProvRel A P (eqCodeM A u u):=
  direct_arith_prov A P hx hx (by simp [arithCodesM])

theorem internal_add_zero (x u:A.α)(hx:NumRel A P x u):
    NewProvRel A P (eqCodeM A (addCodeM A u (zeroCodeM A)) u):=
  direct_arith_prov A P hx hx (by simp [arithCodesM])

theorem internal_add_succ (x y u v:A.α)(hx:NumRel A P x u)(hy:NumRel A P y v):
    NewProvRel A P (eqCodeM A (addCodeM A u (succCodeM A v)) (succCodeM A (addCodeM A u v))):=
  direct_arith_prov A P hx hy (by simp [arithCodesM])

theorem internal_mul_succ (x y u v:A.α)(hx:NumRel A P x u)(hy:NumRel A P y v):
    NewProvRel A P (eqCodeM A (mulCodeM A u (succCodeM A v)) (addCodeM A (mulCodeM A u v) u)):=
  direct_arith_prov A P hx hy (by simp [arithCodesM])

theorem internal_succ_injective (x y u v:A.α)(hx:NumRel A P x u)(hy:NumRel A P y v):
    NewProvRel A P (impM A (eqCodeM A (succCodeM A u) (succCodeM A v)) (eqCodeM A u v)):=
  direct_arith_prov A P hx hy (by simp [arithCodesM])

-- A literal *uniform* truth-to-proof assertion for reflexive numeral equality,
-- not restricted to the standard numerals and not obtained by PR choice.
include P in
theorem numeral_reflexivity_semantic (ρ:A.Env)(x u:PATerm):
    feval A ρ (.imp (numeralAt x u) (newProvAt (eqCodeT u u))):=by
  change feval A ρ (numeralAt x u)→feval A ρ (newProvAt (eqCodeT u u))
  rw [numeralAt_model,newProvAt_model,eqCode_eval]
  exact internal_numeral_refl A P _ _

#print axioms direct_leaf_prov
#print axioms direct_arith_prov
#print axioms internal_numeral_refl
#print axioms internal_add_zero
#print axioms internal_add_succ
#print axioms internal_mul_succ
#print axioms internal_succ_injective
#print axioms numeral_reflexivity_semantic
end ATG.PAResearch.L2725
