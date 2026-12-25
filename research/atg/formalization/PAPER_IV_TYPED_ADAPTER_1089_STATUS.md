# C1089: Actual native clocked verifier compiled to typed acyclic circuits

Four new modules, 34 kernel-checked named theorems. The exact frozen C1088
native machine tableau/layer circuit is now compiled to the existing strict-prior
typed circuit language (not merely an abstract model of circuits).

- PaperIVExprProgram1089: append-only typed gate network for a single Boolean
  expression. Exact semantics; at most 4 times expression node count.
- PaperIVExprForest1089: actual forest append compiles simultaneous output maps;
  each field's output exact and total size bounded by summed node budget.
- PaperIVExprCross1089: actual cross-arity wiring and prior-gate renumbering,
  preserving earlier gates, and connecting each input of appended program to
  its designated earlier output wire. Layer composition adds gate counts.
- PaperIVVerifierTyped1089: enumerates actual native tableau fields, compiles
  actual initial layer, compiles single transition and iterates exactly T
  layers. The accept-state output is selected from the final layer.

Main theorem `ATG.PaperIVExprProgram1089.verifier_compiled_exact`:
for every actual PNP.TM machine tm, fixed x, certificate width d, clock T,
and certificate a:Fin d→Bool,
`value (verifierCompiled tm x d T) a = true ↔ acceptsIn tm (encodeSD x (certWord a)) T`.
The machine is deterministic and halts frozen, as formalized in C1088.
No circuit-evaluation premise, no assumed output-table completeness.

Gate count is explicitly at most
8F + T·4F·(12+40n),
where F=n+6+10(2|x|+2+d+T+1) and n is the machine nonterminal state count.
For a fixed machine and polynomial d,T this is polynomial. The certificate
bits are the only variables, and all wiring is genuinely prior-index typed.

This is the standard-finite native-to-circuit bridge. It does not by itself
establish an internal bounded-theory compiler, a counting complexity separation,
or independence. Count-preservation after coordinate serialization may be
composed with previously checked C1088 circuit-to-geometric count interface;
that composition is separately tracked.

Validation: all modules compiled with Lean 4.26.0 and pinned Mathlib; 34/34
theorem axiom records, no sorryAx. Unchanged previous sources.
