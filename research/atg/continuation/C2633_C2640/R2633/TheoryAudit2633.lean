import FeasibleLowerBounds.JerabekTheory
import FeasibleLowerBounds.FirstOrderComplete

open FeasibleLowerBounds.Internal
open Word Word.Bootstrap Word.Bootstrap.Jerabek
open FirstOrder FirstOrder.Language
open FeasibleLowerBounds.FirstOrderProof (Proves)

namespace ATG.OliveiraAudit2633

theorem finite_fragment_weaken {φ : L.Sentence}
    (h : Proves Fragment φ) :
    Proves PV₁ φ ∧ ∃ S : Finset L.Sentence,
      (S : L.Theory) ⊆ Fragment ∧ Proves (S : L.Theory) φ :=
  ⟨h.mono fragment_subset,h.support⟩

#print axioms fragment_subset
#print axioms FeasibleLowerBounds.FirstOrderProof.sound
#print axioms FeasibleLowerBounds.FirstOrderProof.complete
#print axioms FeasibleLowerBounds.FirstOrderProof.proof_iff
#print axioms FeasibleLowerBounds.FirstOrderProof.Proves.support
#print axioms finite_fragment_weaken

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``fragment_subset, ``FeasibleLowerBounds.FirstOrderProof.sound,
                ``FeasibleLowerBounds.FirstOrderProof.complete,
                ``FeasibleLowerBounds.FirstOrderProof.proof_iff,
                ``FeasibleLowerBounds.FirstOrderProof.Proves.support,
                ``finite_fragment_weaken] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
end ATG.OliveiraAudit2633
