import FeasibleLowerBounds.JerabekProof
open FeasibleLowerBounds.Internal
open Word Word.Bootstrap Word.Bootstrap.Jerabek
#print axioms fragment_transfer
#print axioms transfer
#print axioms explicit_proof
#print axioms powers_proof
#print axioms fragment_finite
#print axioms finite_proof
#print axioms oliveira
#print axioms consistent
#print axioms FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek.zero_ne_one
open Lean in
run_cmd do
  let allowed := #[``propext,``Classical.choice,``Quot.sound]
  for decl in #[``fragment_transfer,``transfer,``explicit_proof,``powers_proof,
                ``fragment_finite,``finite_proof,``oliveira,``consistent,``FeasibleLowerBounds.Internal.Word.Bootstrap.Jerabek.zero_ne_one] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
