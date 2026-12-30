import FeasibleLowerBounds.Oliveira
import FeasibleLowerBounds.JerabekStandard

open FeasibleLowerBounds.Internal
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open FeasibleLowerBounds.Internal.Oliveira
namespace ATG.OliveiraAudit2633

/-- Extract the first-order conclusion from the actual arbitrary-fanin theorem,
    literal PV₁ derivation, not just standard monotone lower bound. -/
theorem wide_pv (ℓ : Nat) :
    ∃ N, Proves PV₁ (Wide.sentence ℓ (ℓ+max 2 ℓ+2) N) := by
  obtain ⟨N,h,_,_⟩ := theorem44 ℓ
  exact ⟨N,h.proof⟩

theorem wide_finite (ℓ : Nat) :
    ∃ N, ∃ S : Finset L.Sentence, (S : L.Theory) ⊆ Fragment ∧
        Proves (S : L.Theory) (Wide.sentence ℓ (ℓ+max 2 ℓ+2) N) := by
  obtain ⟨N,h,_,_⟩ := theorem44 ℓ
  exact ⟨N,h.finite⟩

theorem exact_binary_pv (ℓ : Nat) :
    ∃ N, Proves PV₁ (Binary.sentence ℓ (max 2 ℓ+1) N) := by
  obtain ⟨N,h,_,_⟩ := theorem44_binary ℓ
  exact ⟨N,h.proof⟩

#print axioms theorem44
#print axioms theorem44_binary
#print axioms problem44
#print axioms problem44_binary
#print axioms theorem43
#print axioms Bound.models
#print axioms wide_iff
#print axioms size44_iff
#print axioms Wide.correct
#print axioms Wide.size_bound
#print axioms wide_pv
#print axioms wide_finite
#print axioms exact_binary_pv

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``theorem44, ``theorem44_binary, ``problem44,
                ``problem44_binary, ``theorem43, ``Bound.models,
                ``wide_iff, ``size44_iff, ``Wide.correct,
                ``Wide.size_bound, ``wide_pv, ``wide_finite,
                ``exact_binary_pv] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
end ATG.OliveiraAudit2633
