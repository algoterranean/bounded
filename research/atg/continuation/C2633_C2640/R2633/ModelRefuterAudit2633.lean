import FeasibleLowerBounds.Inputs
open FeasibleLowerBounds.Internal
#print axioms Inputs.fixed_error
#print axioms Inputs.read_eq
#print axioms Description.positive
#print axioms Description.negative
#print axioms Description.sound
#print axioms Description.fixed_power
#print axioms ColorScan.simultaneous
#print axioms Score.average
#print axioms Score.choose
#print axioms Score.final
#print axioms Graph.test_spec
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for decl in #[``Inputs.fixed_error, ``Inputs.read_eq, ``Description.positive,
                ``Description.negative, ``Description.sound,``Description.fixed_power,
                ``ColorScan.simultaneous, ``Score.average, ``Score.choose,
                ``Score.final, ``Graph.test_spec] do
    for ax in ← collectAxioms decl do
      unless allowed.contains ax do
        throwError "{decl} depends on unexpected axiom {ax}"
