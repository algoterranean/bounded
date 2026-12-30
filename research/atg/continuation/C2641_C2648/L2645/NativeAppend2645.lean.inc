
namespace ATG.PAResearch.L2645
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2621 ATG.PAResearch.L2637Core
open Arithmetic (feval)

theorem native_guard_forced_failure (a b:Nat) (A:Arithmetic.{0}) (P:ModelsPA A)
    (ρ:A.Env) (hD:feval A ρ PA_TDec):
    ¬feval A (fun _=>A.zero) (guardSentence (denseGraphSigma a b) delta_window.no):=by
  apply dense_guard_forced_failure delta_window.no a b A P
  intro hc
  apply ((negative_iff_uniform_windows A P ρ).mpr ?_) hD
  intro K
  obtain ⟨B,hB⟩:=hc K
  refine ⟨B,(window_eval A P B K).mp ?_⟩
  exact (feval_expanded A (core_of_literal_PA A P) (windowEnv A B K) windowD).mpr hB

theorem native_guard_standard_true (a b:Nat)
    (h:∀K:Nat,Covers StandardNat StandardNat_PA K (2^(2^(a*K+b)+1))):
    feval StandardNat (fun _=>(0:Nat)) (guardSentence (denseGraphSigma a b) delta_window.no):=by
  apply dense_guard_standard_true delta_window.no a b
  intro K
  change feval StandardNat (windowEnv StandardNat (2^(2^(a*K+b)+1)) K) windowD
  rw [←feval_expanded StandardNat (core_of_literal_PA StandardNat StandardNat_PA),window_eval StandardNat StandardNat_PA]
  exact h K

#print axioms native_guard_forced_failure
#print axioms native_guard_standard_true
end ATG.PAResearch.L2645
