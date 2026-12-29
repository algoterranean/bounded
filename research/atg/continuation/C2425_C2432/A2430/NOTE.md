# C2430 — literal bounded-verifier closure

## New checked native construction

`NativeVerifier2430.lean` imports the actual archived `BinaryPVBoundedInduction` and `BinaryPVGrammarBits` (no ersatz syntax). The following are machine-checked in Lean 4.26.0:

* `lowCode_exact`: a formed binary notation-recursion program computes the low bits modulo 2 to the power of the given clock's bit length.
* `upperCode_bound`, `upperTerm_bound`, `certUpper_dom`: every actual fixed formed bound has a formed monotone majorant. Bounded recursion uses its syntactic bounding code. The dependent certificate bound for a quantified y≤t is enlarged by evaluating the majorant at t, not by a non-polytime maximum.
* `packCert`, `packed_projection`: an original bounded witness and its NP certificate are packed by a formed polynomial-size bound; the compiled literal open formula performs both exact bound tests and the substituted original verifier. Original witness extraction is a formed term, with no extra witness adjoined to the model.
* `certAnd`, `formedNP_exists`, `fixed_bounded_truth_NP`: conjunction and bounded existential closure are proved by actual formed certificates; disjunction, implication, and bounded universal use complement closure. Structural recursion covers all actual fixed BForm constructors.
* `literal_packed_verifier`: for every fixed bounded matrix and formed existential bound, provides the formed bound, open test, and projection; these are exactly the standard completeness/correctness requirements of A2422's PackedVerifier.

These results depend only on formed strict-existential NP complement closure, not on a bounded elementary submodel or final induction axioms. Audit outputs for all central theorems list only Lean's standard propext, Classical.choice and Quot.sound.

## Standard external hypothesis interface

`StandardBridge2430.lean` pins the *ordinary* self-delimiting machine-verifier definition already in `PNP.Complexity.ForwardNP.Foundations`, not the older delimiterless concatenation NP definition. The intended contract is ordinary NP closure under complement plus a native machine↔formed verifier compiler for fixed tuples. The tuple decoder is total (malformed inputs default to zero data), so the language complement is literal. This adapter does not claim the general compiler has already been formalized: its two directions are the remaining standard Cobham compilation obligations (polynomial tuple handling, formed function polynomial evaluation and converse). The full actual T₂ model theorem also still requires the independent native strict Cook source bridge and model integration.

No archive edits, commits or pushes.
