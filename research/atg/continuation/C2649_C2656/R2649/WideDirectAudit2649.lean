import FeasibleLowerBounds.OliveiraWide
import FeasibleLowerBounds.JerabekStandard
open FeasibleLowerBounds.Internal
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open FeasibleLowerBounds.Internal.Oliveira
namespace ATG.OliveiraAudit2649

/-- The actual original direct finite-fanin sentence itself, no selector
as a premise and no ordinary finite packing assumption. -/
theorem wide_direct_pv (ℓ : Nat) :
    ∃ k ≥ 3, ∃ N, Proves PV₁ (Wide.sentence ℓ k N) := by
  obtain ⟨k,hk,N,h⟩ := problem44 ℓ
  exact ⟨k,hk,N,h.proof⟩

theorem wide_direct_finite (ℓ : Nat) :
    ∃ k ≥ 3, ∃ N, ∃ S : Finset L.Sentence,
      (S : L.Theory) ⊆ Fragment ∧
      Proves (S : L.Theory) (Wide.sentence ℓ k N) := by
  obtain ⟨k,hk,N,h⟩ := problem44 ℓ
  exact ⟨k,hk,N,h.finite⟩

#print axioms problem44
#print axioms Wide.proof
#print axioms Wide.no_circuit
#print axioms Wide.correct
#print axioms Wide.evaluated
#print axioms Wide.unique
#print axioms Wide.size_bound
#print axioms Wide.read_supply
#print axioms Wide.check_iff
#print axioms wide_iff
#print axioms wide_direct_pv
#print axioms wide_direct_finite

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``problem44,``Wide.proof,``Wide.no_circuit,``Wide.correct,``Wide.evaluated,
                ``Wide.unique,``Wide.size_bound,``Wide.read_supply,``Wide.check_iff,
                ``wide_iff,``wide_direct_pv,``wide_direct_finite] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
end ATG.OliveiraAudit2649
