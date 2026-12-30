import DenseBarrier2637
namespace ATG.PAResearch.L2637
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2613 ATG.PAResearch.L2621 ATG.PAResearch.L2629
open Arithmetic (feval push)
set_option maxHeartbeats 1500000

-- Exact pure Pi1 guard for standard correctness of a particular Sigma1
-- counterexample majorant graph. A PA + D model must violate this guard
-- if the graph is total in PA (irrespective of standard correctness).
def majorantGuard {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f):DFormula:=
  allK 3 (.neg (badMajorant s).matrix)

theorem majorantGuard_literal {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f):
    ∃mat,Nonempty (PureBounded mat) ∧ majorantGuard s=allK 3 mat:=by
  refine ⟨.neg (badMajorant s).matrix,?_,rfl⟩
  exact ⟨.neg (toPureBounded (normalizeBounded (badMajorant s).bounded))⟩

theorem majorantGuard_exact {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f)
    (M:Arithmetic.{0}) (PM:ModelsPA M):
    feval M (fun _=>M.zero) (majorantGuard s) ↔
      ∀K B,feval M (windowEnv M B K) f→Covers M PM K B:=by
  classical
  unfold majorantGuard
  change (∀k b w:M.α,¬feval M (push w (closedPair M b k)) (badMajorant s).matrix) ↔ _
  constructor
  · intro h K B hg
    by_contra hc
    obtain ⟨w,hw⟩:=(badMajorant_eval M PM s B K).mpr ⟨hg,hc⟩
    exact h K B w hw
  · intro h K B w hw
    obtain ⟨hg,hc⟩:=(badMajorant_eval M PM s B K).mp ⟨w,hw⟩
    exact hc (h K B hg)

theorem barePA_positive_forces_guard_failure {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f)
    (ht:ModelTotal f) (M:Arithmetic.{0}) (PM:ModelsPA M) (ρ:M.Env)
    (hD:feval M ρ PA_TDec):
    ¬feval M (fun _=>M.zero) (majorantGuard s):=by
  intro hg
  have hC:∀K,∃B,Covers M PM K B:=by
    intro K
    obtain ⟨B,hB,_⟩:=ht M PM K
    exact ⟨B,(majorantGuard_exact s M PM).mp hg K B hB⟩
  exact ((negative_iff_uniform_windows M PM ρ).mpr hC) hD

-- Bare PA can exclude D if this very guard holds in every genuine PA
-- model. Standard truth alone does not imply that second premise.
theorem barePA_excluded_by_model_guard {f:DFormula} (s:ATG.PAResearch.L2621.Sigma f)
    (ht:ModelTotal f)
    (hp:∀M:Arithmetic.{0},ModelsPA M→feval M (fun _=>M.zero) (majorantGuard s)):
    ¬PositivePA:=by
  rintro ⟨M,PM,ρ,hD⟩
  exact barePA_positive_forces_guard_failure s ht M PM ρ hD (hp M PM)

theorem dense_guard_true (a b:Nat)
    (h:∀K:Nat,Covers StandardNat StandardNat_PA K (2^(2^(a*K+b)+1))):
    feval StandardNat (fun _=>(0:Nat)) (majorantGuard (denseBound_sigma a b)):=by
  apply (majorantGuard_exact (denseBound_sigma a b) StandardNat StandardNat_PA).mpr
  intro K B hg
  rw [(denseBound_standard a b B K).mp hg]
  exact h K

theorem barePA_positive_forces_dense_guard_failure (a b:Nat)
    (M:Arithmetic.{0}) (PM:ModelsPA M) (ρ:M.Env) (hD:feval M ρ PA_TDec):
    ¬feval M (fun _=>M.zero) (majorantGuard (denseBound_sigma a b)):=
  barePA_positive_forces_guard_failure (denseBound_sigma a b) (denseBound_total a b) M PM ρ hD

#print axioms majorantGuard_literal
#print axioms majorantGuard_exact
#print axioms barePA_positive_forces_guard_failure
#print axioms barePA_excluded_by_model_guard
#print axioms dense_guard_true
#print axioms barePA_positive_forces_dense_guard_failure
end ATG.PAResearch.L2637
