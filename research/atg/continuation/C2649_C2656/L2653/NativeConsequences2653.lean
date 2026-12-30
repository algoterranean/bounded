import Native2653
import NumeralAbs2653
namespace ATG.PAResearch.L2653
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2621 ATG.PAResearch.L2637Core ATG.PAResearch.L2645
open Arithmetic (feval)
set_option maxHeartbeats 1500000

-- A PA + D model under standard P≠NP has an actually uncovered
-- nonstandard native roster size. Each standard size is covered in
-- every PA model by upward absoluteness of the real Σ1 window graph.
theorem native_positive_nonstandard_roster (hneg:¬PNP.Complexity.PeqNP)
    (M:Arithmetic.{0}) (PM:ModelsPA M) (ρ:M.Env) (hD:feval M ρ PA_TDec):
    ∃K:M.α,(∀n:Nat,K≠standardEmbed M n)∧∀B:M.α,¬Covers M PM K B:=by
  have hn:¬feval StandardNat (fun _=>(0:Nat)) PA_TDec :=
    fun hp=>hneg ((standard_named_PeqNP _).mp hp)
  have hs:∀K:Nat,∃B:Nat,feval StandardNat (graphEnv StandardNat B K) windowD:=by
    intro K
    obtain ⟨B,hB⟩:=(negative_iff_uniform_windows StandardNat StandardNat_PA _).mp hn K
    exact ⟨B,(feval_expanded StandardNat (core_of_literal_PA StandardNat StandardNat_PA) (windowEnv StandardNat B K) windowD).mp
      ((window_eval StandardNat StandardNat_PA B K).mpr hB)⟩
  have hfail:¬∀K:M.α,∃B:M.α,feval M (graphEnv M B K) windowD:=by
    intro hc
    apply ((negative_iff_uniform_windows M PM ρ).mpr ?_) hD
    intro K
    obtain ⟨B,hB⟩:=hc K
    exact ⟨B,(window_eval M PM B K).mp
      ((feval_expanded M (core_of_literal_PA M PM) (windowEnv M B K) windowD).mpr hB)⟩
  obtain ⟨K,hK,hgap⟩:=coverage_gap_nonstandard M PM delta_window.yes hs hfail
  refine ⟨K,hK,?_⟩
  intro B hc
  exact hgap B ((feval_expanded M (core_of_literal_PA M PM) (windowEnv M B K) windowD).mp
    ((window_eval M PM B K).mpr hc))

-- Even a bare positive PA model that violates the global true guard
-- satisfies every single standard numerical instance of the dense bound.
theorem native_dense_standard_bound_every_PA (a b:Nat)
    (h:∀K:Nat,Covers StandardNat StandardNat_PA K ((2:Nat)^(2^(a*K+b)+1)))
    (M:Arithmetic.{0}) (PM:ModelsPA M) (K:Nat):
    Covers M PM (standardEmbed M K) (standardEmbed M ((2:Nat)^(2^(a*K+b)+1))) :=by
  let B:Nat := 2^(2^(a*K+b)+1)
  have hs:feval StandardNat (graphEnv StandardNat B K) windowD:=
    (feval_expanded StandardNat (core_of_literal_PA StandardNat StandardNat_PA) (windowEnv StandardNat B K) windowD).mp
      ((window_eval StandardNat StandardNat_PA B K).mpr (h K))
  have hm:=sigma_standard_upward M PM delta_window.yes (graphEnv StandardNat B K) hs
  rw [graphEnv_standard M B K] at hm
  exact (window_eval M PM _ _).mp
    ((feval_expanded M (core_of_literal_PA M PM) (windowEnv M (standardEmbed M B) (standardEmbed M K)) windowD).mpr hm)

-- Under dense standard coverage and an existing bare positive model,
-- a concrete true Pi1 guard is already independent of bare PA.
-- This is a consequence, not a new sufficient hypothesis for PA+D.
theorem denseNativeGuard_independent_if_positive (a b:Nat)
    (h:∀K:Nat,Covers StandardNat StandardNat_PA K ((2:Nat)^(2^(a*K+b)+1)))
    (hp:PositivePA):
    (∃M:Arithmetic.{0},ModelsPA M∧feval M (fun _=>M.zero) (denseNativeGuard a b))∧
    (∃N:Arithmetic.{0},ModelsPA N∧¬feval N (fun _=>N.zero) (denseNativeGuard a b)):=by
  refine ⟨⟨StandardNat,StandardNat_PA,denseNativeGuard_standard a b h⟩,?_⟩
  obtain ⟨M,PM,ρ,hD⟩:=hp
  exact ⟨M,PM,denseNativeGuard_refuted_in_positive a b M PM ρ hD⟩

-- A proof-sensitive exact bare-PA characterization. Each graph may
-- have its own PA countermodel, without assuming a common D-positive
-- model. It is still equivalent to the target and is not presented as
-- an independent ordinary complexity assumption.
def EachNativeGuardCountermodel : Prop :=
  ∀(f:DFormula) (s:ATG.PAResearch.L2621.Sigma f),ModelTotal f→
    ∃M:Arithmetic.{0},ModelsPA M∧
      ¬feval M (fun _=>M.zero) (guardSentence s delta_window.no)

theorem barePA_positive_iff_each_guard_countermodel :
    PositivePA↔EachNativeGuardCountermodel:=by
  classical
  constructor
  · rintro ⟨M,PM,ρ,hD⟩ f s ht
    refine ⟨M,PM,?_⟩
    intro hg
    apply ((negative_iff_uniform_windows M PM ρ).mpr ?_) hD
    intro K
    obtain ⟨B,hB,_⟩:=ht M PM K
    have hw:feval M (graphEnv M B K) windowD:=
      (guard_exact s delta_window.no M PM).mp hg K B hB
    exact ⟨B,(window_eval M PM B K).mp
      ((feval_expanded M (core_of_literal_PA M PM) (windowEnv M B K) windowD).mpr hw)⟩
  · intro h
    by_contra hn
    have ht:ModelTotal leastWindowD:=(no_positive_iff_model_total).mp hn
    obtain ⟨M,PM,hM⟩:=h leastWindowD delta_least.yes ht
    apply hM
    apply (guard_exact delta_least.yes delta_window.no M PM).mpr
    intro K B hg
    have hc:=((leastWindow_eval M PM B K).mp hg).1
    exact (feval_expanded M (core_of_literal_PA M PM) (windowEnv M B K) windowD).mp
      ((window_eval M PM B K).mpr hc)

#print axioms native_positive_nonstandard_roster
#print axioms native_dense_standard_bound_every_PA
#print axioms denseNativeGuard_independent_if_positive
#print axioms barePA_positive_iff_each_guard_countermodel
end ATG.PAResearch.L2653
