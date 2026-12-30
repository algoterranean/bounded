import StrongMajorant2653
import NativeConsequences2653
namespace ATG.PAResearch.L2661
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2589 ATG.PAResearch.L2613 ATG.PAResearch.L2621 ATG.PAResearch.L2629 ATG.PAResearch.L2653
open Arithmetic (feval)
set_option maxHeartbeats 1500000

-- Literal Q with its free tail fixed to zero, including every closed PA
-- sentence. These are semantic PA consequences/countermodels, not an
-- assertion that a separate PA proof checker was implemented here.
def RefutedInPA (Q:DFormula):Prop :=
  ∃M:Arithmetic.{0},ModelsPA M∧¬feval M (fun _=>M.zero) Q

def RefutedInTruePi1PA (Q:DFormula):Prop :=
  ∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧¬feval M (fun _=>M.zero) Q

def NegativeDominates (Q:DFormula):Prop :=
  ∀(M:Arithmetic.{0}),ModelsPA M→∀ρ:M.Env,
    ¬feval M ρ PA_TDec→feval M (fun _=>M.zero) Q

theorem bare_positive_of_separator {Q:DFormula} (hQ:RefutedInPA Q)
    (hred:NegativeDominates Q):PositivePA:=by
  classical
  obtain ⟨M,PM,hQ⟩:=hQ
  let ρ:M.Env:=fun _=>M.zero
  have hp:feval M ρ PA_TDec:=by
    by_contra hn;exact hQ (hred M PM ρ hn)
  exact ⟨M,PM,ρ,hp⟩

theorem bare_independence_of_separator {Q:DFormula} (hneg:¬PNP.Complexity.PeqNP)
    (hQ:RefutedInPA Q) (hred:NegativeDominates Q):
    PositivePA ∧ ∃N:Arithmetic.{0},ModelsPA N∧∃ρ:N.Env,¬feval N ρ PA_TDec:=by
  refine ⟨bare_positive_of_separator hQ hred,⟨StandardNat,StandardNat_PA,(fun _=>(0:Nat)),?_⟩⟩
  intro hp
  exact hneg ((standard_named_PeqNP _).mp hp)

theorem strong_positive_of_separator {Q:DFormula} (hQ:RefutedInTruePi1PA Q)
    (hred:NegativeDominates Q):
    ∃M:Arithmetic.{0},ModelsPA M∧TruePi1Model M∧∃ρ:M.Env,feval M ρ PA_TDec:=by
  classical
  obtain ⟨M,PM,hπ,hQ⟩:=hQ
  let ρ:M.Env:=fun _=>M.zero
  have hp:feval M ρ PA_TDec:=by
    by_contra hn;exact hQ (hred M PM ρ hn)
  exact ⟨M,PM,hπ,ρ,hp⟩

-- If a proposed separator remains unprovable after adding all true
-- universal arithmetic facts, any valid PA implication from P≠NP to
-- that separator is obstructed by a standard-correct PA-total majorant.
theorem standard_majorant_blocks_strong_separator {Q:DFormula} (hm:SigmaMajorant)
    (hQ:RefutedInTruePi1PA Q):¬NegativeDominates Q:=by
  intro hr
  exact sigma_majorant_excludes_truePi1_positive hm (strong_positive_of_separator hQ hr)

theorem dense_actual_coverage_blocks_strong_separator (a b:Nat) {Q:DFormula}
    (hc:∀K:Nat,Covers StandardNat StandardNat_PA K ((2:Nat)^(2^(a*K+b)+1)))
    (hQ:RefutedInTruePi1PA Q):¬NegativeDominates Q:=by
  intro hr
  exact denseNativeCoverage_excludes_truePi1 a b hc (strong_positive_of_separator hQ hr)

-- Any successful separator of the stronger sort would already give
-- arbitrarily large escapes from every PA-total pure Σ1 majorant.
theorem strong_separator_forces_escape {Q:DFormula} (hQ:RefutedInTruePi1PA Q)
    (hr:NegativeDominates Q):
    ∀f:DFormula,Nonempty (ATG.PAResearch.L2621.Sigma f)→ModelTotal f→∀N:Nat,
      ∃K B:Nat,N≤K∧feval StandardNat (windowEnv StandardNat B K) f∧
        ¬Covers StandardNat StandardNat_PA K B :=
  purePi1_positive_iff_unbounded_sigma_escape.mp (strong_positive_of_separator hQ hr)

-- Under P≠NP, expressed against the actual least-window function.
theorem strong_separator_forces_least_outruns {Q:DFormula} (hneg:¬PNP.Complexity.PeqNP)
    (hQ:RefutedInTruePi1PA Q) (hr:NegativeDominates Q):
    ∀f:DFormula,Nonempty (ATG.PAResearch.L2621.Sigma f)→ModelTotal f→∀N:Nat,
      ∃K B L:Nat,N≤K∧feval StandardNat (windowEnv StandardNat B K) f∧
        feval StandardNat (windowEnv StandardNat L K) leastWindowD∧B<L :=
  (purePi1_positive_iff_least_outruns hneg).mp (strong_positive_of_separator hQ hr)

-- True pure Pi1 separators can have PA countermodels but by definition
-- cannot have countermodels in the strong extension. Thus the strong
-- obstruction above does not by itself preclude PA-only separators.
theorem true_literalPi1_has_no_strong_countermodel (k:Nat) {f:DFormula}
    (p:PureBounded f)
    (hs:feval StandardNat (fun _=>(0:Nat)) (allK k f)):
    ¬RefutedInTruePi1PA (allK k f):=by
  rintro ⟨M,PM,hπ,hf⟩
  exact hf (hπ k f ⟨p⟩ hs)

#print axioms bare_positive_of_separator
#print axioms bare_independence_of_separator
#print axioms strong_positive_of_separator
#print axioms standard_majorant_blocks_strong_separator
#print axioms dense_actual_coverage_blocks_strong_separator
#print axioms strong_separator_forces_escape
#print axioms strong_separator_forces_least_outruns
#print axioms true_literalPi1_has_no_strong_countermodel
end ATG.PAResearch.L2661
