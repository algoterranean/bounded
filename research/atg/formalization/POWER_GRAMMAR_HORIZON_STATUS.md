# Paper I thm:pow2 actual arithmetic/horizon bridge (not full theorem)

PowerGrammarHorizon.lean, pinned Lean 4.26.0/Mathlib, clean exit 0, minor
existing lint style warning only. All 13 theorem axiom outputs in
POWER_GRAMMAR_HORIZON_AXIOMS.txt; no sorryAx or unproved mathematical axiom.
SHA 5455dbb297cf299cbc1dc1038d92b5f8f5d8a482481242065dfd8b3036ccf53e.

* Literal old-language P2num requires n>0 and every odd divisor≤n to be 1.
  Both directions of its standard equivalence with n=2^k are actually proved
  by strong induction and odd divisor descent (no factorization oracle).
  P2Raw additionally checks precise marked length n+1, marker at n, all
  data bits zero. Its standard semantics is proved.
* Choose the polynomial grammar depth J_i=(i+2)^2 in the actual quotient.
  For every fixed standard k, (i+2)^k≤(2^(i+2))^k≤2^J_i eventually:
  use i+2≤2^(i+2), k≤i+2 eventually and exact product exponents. Therefore
  **every actual cut number** is ≤[2^J_i], without assuming a cut
  exponentiation function.
* P2Raw_cut_horizon proves actual literal P2Raw truth in canonicalCut
  iff an ultrafilter-large set of coordinate inputs are valid marked
  unary words of length 2^r with r≤J_i. The standard doubling-grammar
  semantic language proof already in PaperI.gparse_iff identifies these
  lengths with that grammar's derivation lengths, but a combined Lean
  theorem importing that grammar model is still to be checked.
* Additional genuine bounded-polynomial relational representation of
  the doubling grammar binary rules, S=0, A_i=i+1. Define all rules
  literally by canonical trimmed finite bit array over nested CN pair
  addresses. Prove exact bit membership at every in-range triple and
  length≤pair(pair(J,J),J)+1. Actual quotient of these canonical arrays at
  J_i is retained in the canonical cut, by explicit closure under the
  polynomial pairing operations.

This is substantive checked progress on the actual arithmetic horizon and
input-language side of thm:pow2, plus an auxiliary relational binary-rule
array, NOT yet an exact manuscript grammar encoding, actual terminal-rule
array, full parse/CYK theorem, or one of the four manuscript lower sentences.
Next obligations: authentic grammar record encoder/checker and equality
with the actual finite rule relation, actual parsed trees and complete CYK
arrays with polynomial bounds and exact soundness/completeness, full
unbounded syntax closure, standard language non-context-freeness and
countermodel-proof connection for each of the four statements. No claim
for PV1 from this Lean module. No new proof or approximation assumption
replaces these obligations.

Compile with current checked isolated MonotoneTV0.olean on LEAN_PATH, via
pinned Mathlib lake env lean PowerGrammarHorizon.lean.
