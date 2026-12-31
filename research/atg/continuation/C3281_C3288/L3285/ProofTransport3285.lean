import ClosedRun3285
import GodelConsequences2805
namespace ATG.PAResearch.L3285
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.L2709
open Arithmetic (feval)
set_option maxHeartbeats 3500000
attribute [local irreducible] closedRun3285 PA_TDec

-- The exact modelwise equivalence above is established in Lean.
-- Actual Hilbert proofs of implications are supplied by the standard
-- completeness interface, explicitly a premise until completeness itself
-- is formalized for this exact calculus.
theorem positiveTransport3285(hc:HilbertComplete2805):
    Nonempty (HilbertPA (.imp PA_TDec closedRun3285))∧
    Nonempty (HilbertPA (.imp closedRun3285 PA_TDec)):=by
  exact ⟨hc _ (fun A P ρ=>(closedRunEquivalent3285 A P ρ).mp),
    hc _ (fun A P ρ=>(closedRunEquivalent3285 A P ρ).mpr)⟩

theorem negativeTransport3285(hc:HilbertComplete2805):
    Nonempty (HilbertPA (.imp (.neg PA_TDec) (.neg closedRun3285)))∧
    Nonempty (HilbertPA (.imp (.neg closedRun3285) (.neg PA_TDec))):=by
  exact ⟨hc _ (fun A P ρ hn h=>hn ((closedRunEquivalent3285 A P ρ).mpr h)),
    hc _ (fun A P ρ hn h=>hn ((closedRunEquivalent3285 A P ρ).mp h))⟩

theorem literalProvableTransport3285(hc:HilbertComplete2805):
    (Nonempty (HilbertPA PA_TDec)↔Nonempty (HilbertPA closedRun3285))∧
    (Nonempty (HilbertPA (.neg PA_TDec))↔Nonempty (HilbertPA (.neg closedRun3285))):=by
  obtain ⟨⟨pos⟩,⟨pos'⟩⟩:=positiveTransport3285 hc
  obtain ⟨⟨neg⟩,⟨neg'⟩⟩:=negativeTransport3285 hc
  exact ⟨⟨fun ⟨p⟩=>⟨.mp pos p⟩,fun ⟨p⟩=>⟨.mp pos' p⟩⟩,
    ⟨fun ⟨p⟩=>⟨.mp neg p⟩,fun ⟨p⟩=>⟨.mp neg' p⟩⟩⟩

-- The standard-form Hilbert proof relation is itself the prior normalized
-- literal PA predicate. Transport therefore also applies to nonstandard
-- model proof codes for either polarity, not just external standard proofs.
theorem normalizedTransport3285(hc:HilbertComplete2805)
    (A:Arithmetic.{0})(P:ModelsPA A)(ρ:A.Env):
    (feval A ρ (normOf2797 PA_TDec)↔feval A ρ (normOf2797 closedRun3285))∧
    (feval A ρ (normOf2797 (.neg PA_TDec))↔feval A ρ (normOf2797 (.neg closedRun3285))):=by
  obtain ⟨⟨pos⟩,⟨pos'⟩⟩:=positiveTransport3285 hc
  obtain ⟨⟨neg⟩,⟨neg'⟩⟩:=negativeTransport3285 hc
  exact ⟨⟨normHBL2_fixed A P ρ _ _ (normHBL1_fixed A P ρ pos),
      normHBL2_fixed A P ρ _ _ (normHBL1_fixed A P ρ pos')⟩,
    ⟨normHBL2_fixed A P ρ _ _ (normHBL1_fixed A P ρ neg),
      normHBL2_fixed A P ρ _ _ (normHBL1_fixed A P ρ neg')⟩⟩

theorem independenceTransport3285(hc:HilbertComplete2805):
    (¬Nonempty (HilbertPA PA_TDec)∧¬Nonempty (HilbertPA (.neg PA_TDec)))↔
    (¬Nonempty (HilbertPA closedRun3285)∧¬Nonempty (HilbertPA (.neg closedRun3285))):=by
  obtain ⟨p,n⟩:=literalProvableTransport3285 hc
  exact and_congr (not_congr p) (not_congr n)

#print axioms positiveTransport3285
#print axioms negativeTransport3285
#print axioms literalProvableTransport3285
#print axioms normalizedTransport3285
#print axioms independenceTransport3285
end ATG.PAResearch.L3285
