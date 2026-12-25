# Concrete bounded-power counterexample in the canonical cut

PowerCut.lean compiled in pinned Lean/Mathlib with all four theorem axiom
checks passing (table_bit, standard_power_witness, coordinate_bound,
cut_no_power_witness). Only standard Lean foundations. SHA-256
762be24a4be3515e70424465dedc1c991005a456231f69cb8e0f0ae1d4ca86f6.

Actual old bounded language matrix powerCheck has free number slots 0=m,
1=n, 2=b, and string slot 0=X. It requires m≥1; initial bit at the
row-0/value-1 address; and for every i<n and represented value v≤m
in row i, a next represented value w≤m equal to b*v in row i+1.
Rows use literal arithmetic address i*(m+1)+v. The matrix does NOT
require uniqueness of row values, which is not needed for its stated
lower bound; the standard exhibited table is one-hot in each row.

The guarded assertion that for each b≥1 and n there exist m,X with
powerCheck is standard true: m=b^n and a genuine finite Boolean list
by quotient/remainder row lookup, trimmed to canonical length, verifies
the exact bounded matrix. In any standard coordinate any successful
matrix implies b^n≤m by induction along the forced successors.

The canonical model valuation b=n=[i↦i+2] is retained in the actual
polynomial number cut; no m,X in that cut can satisfy powerCheck.
The real bounded absoluteness and coordinate Łoś force m≥[i↦(i+2)^(i+2)],
which contradicts actual initiality and enormous_not_poly. This is a
concrete standard-true, canonical-cut-false exact bounded-matrix
existence assertion, albeit one that can require enormous witnesses.
It is not a formulation-independent EXP theorem, a uniqueness or
full-history checker, a manuscript SAT claim or a proof for other
bounded arithmetic theories.

Compile after canonical module olean is in the isolated build folder:
in the pinned Mathlib source directory use
LEAN_PATH="$build:$LEAN_PATH" lake env lean "$here/PowerCut.lean".

PowerCutProof.lean now proves the literal closed guarded sentence standard true (raw standard semantic valuations with canonical generated witnesses), cut false, and actual no-premise syntactic theorem power_sentence_unprovable : ¬ Provable V0.Axiom PowerSentence via checked CanonicalV0Proof. Four additional clean theorem prints; final SHA dd6e03f3af7412c57fbfb089f3e9835b9c7b59174f3b3708371260d4c58be912. The standard canonical structure's complete axiom satisfaction theorem has not yet been instantiated for a syntactic negation nonproof in Lean; do not call this full two-sided formal independence.
