
namespace ATG.PAResearch.L2653
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2613 ATG.PAResearch.L2621 ATG.PAResearch.L2637Core ATG.PAResearch.L2645
open Arithmetic (feval)
set_option maxHeartbeats 1500000

-- This is a genuinely literal pure Π1 sentence using the exact old
-- native window's complement certificate, not an arbitrary predicate.
def denseNativeGuard (a b:Nat):DFormula :=
  guardSentence (denseGraphSigma a b) delta_window.no

theorem denseNativeGuard_pi1 (a b:Nat):
    ∃m:DFormula,Nonempty (PureBounded m)∧denseNativeGuard a b=allK 3 m:=by
  refine ⟨guardMatrix (denseGraphSigma a b) delta_window.no,?_,rfl⟩
  exact ⟨toPureBounded (guardLiteral (denseGraphSigma a b) delta_window.no)⟩

theorem denseNativeGuard_standard (a b:Nat)
    (h:∀K:Nat,Covers StandardNat StandardNat_PA K ((2:Nat)^(2^(a*K+b)+1))):
    feval StandardNat (fun _=>(0:Nat)) (denseNativeGuard a b) :=
  native_guard_standard_true a b h

theorem denseNativeGuard_refuted_in_positive (a b:Nat)
    (M:Arithmetic.{0}) (PM:ModelsPA M) (ρ:M.Env) (hD:feval M ρ PA_TDec):
    ¬feval M (fun _=>M.zero) (denseNativeGuard a b) :=
  native_guard_forced_failure a b M PM ρ hD

-- Exact model-theoretic strength: *standard* correctness at the explicit
-- bound excludes a true-Pi1 positive model, not necessarily bare PA.
theorem denseNativeCoverage_excludes_truePi1 (a b:Nat)
    (h:∀K:Nat,Covers StandardNat StandardNat_PA K ((2:Nat)^(2^(a*K+b)+1))):
    ¬(∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec):=by
  rintro ⟨M,PM,hπ,ρ,hD⟩
  obtain ⟨m,hm,he⟩:=denseNativeGuard_pi1 a b
  have hg:=denseNativeGuard_standard a b h
  rw [he] at hg
  have hguard:=hπ 3 m hm hg
  rw [←he] at hguard
  exact denseNativeGuard_refuted_in_positive a b M PM ρ hD hguard

-- Bare PA exclusion needs a proof-sensitive all-model correctness
-- premise for this very pure Π1 guard.
theorem denseNativeGuard_allModel_excludes_barePA (a b:Nat)
    (h:∀M:Arithmetic.{0},ModelsPA M→feval M (fun _=>M.zero) (denseNativeGuard a b)):
    ¬PositivePA:=by
  rintro ⟨M,PM,ρ,hD⟩
  exact denseNativeGuard_refuted_in_positive a b M PM ρ hD (h M PM)

#print axioms denseNativeGuard_pi1
#print axioms denseNativeGuard_standard
#print axioms denseNativeGuard_refuted_in_positive
#print axioms denseNativeCoverage_excludes_truePi1
#print axioms denseNativeGuard_allModel_excludes_barePA
end ATG.PAResearch.L2653
