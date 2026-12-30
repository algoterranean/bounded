import FeasibleLowerBounds.JerabekStandard
open FeasibleLowerBounds.Internal
open Word Word.Bootstrap Word.Bootstrap.Jerabek
#print axioms Standard.axiom_valid
#print axioms Standard.model
#print axioms Standard.run_eq
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Standard.axiom_valid, ``Standard.model, ``Standard.run_eq] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
