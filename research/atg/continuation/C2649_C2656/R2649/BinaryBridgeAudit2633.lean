import FeasibleLowerBounds.OliveiraClique
import FeasibleLowerBounds.JerabekStandard

open FeasibleLowerBounds.Internal
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)
open FeasibleLowerBounds.Internal.Oliveira
namespace ATG.OliveiraAudit2633

/-- Extract exactly a PV₁ derivation of an ordinary binary DAG mismatch
    sentence, without supplying the selector as an argument. -/
theorem binary_pv (ℓ : Nat) :
    ∃ k ≥ 3, ∃ N, Proves PV₁ (Binary.sentence ℓ k N) := by
  obtain ⟨k,hk,N,h⟩ := problem44_binary ℓ
  exact ⟨k,hk,N,h.proof⟩

theorem binary_finite (ℓ : Nat) :
    ∃ k ≥ 3, ∃ N, ∃ S : Finset L.Sentence,
      (S : L.Theory) ⊆ Fragment ∧
      Proves (S : L.Theory) (Binary.sentence ℓ k N) := by
  obtain ⟨k,hk,N,h⟩ := problem44_binary ℓ
  exact ⟨k,hk,N,h.finite⟩

#print axioms problem44_binary
#print axioms Binary.proof
#print axioms binary_iff
#print axioms lower_iff
#print axioms finish
#print axioms fragment_subset
#print axioms FeasibleLowerBounds.FirstOrderProof.proof_iff
#print axioms Standard.axiom_valid
#print axioms binary_pv
#print axioms binary_finite

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``problem44_binary, ``Binary.proof, ``binary_iff,
                ``lower_iff, ``finish, ``fragment_subset,
                ``FeasibleLowerBounds.FirstOrderProof.proof_iff,
                ``Standard.axiom_valid, ``binary_pv, ``binary_finite] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
end ATG.OliveiraAudit2633
