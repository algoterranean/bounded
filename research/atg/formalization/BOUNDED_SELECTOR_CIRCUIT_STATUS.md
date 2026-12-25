# Actual bounded coordinate selector and formula circuit (fifth pass)

All three source modules are independently clean on the pinned Lean 4.26.0,
Mathlib cache as applicable. Every one of the 38 theorem declarations is
covered by a `#print axioms` report; only ordinary Lean logical dependencies
occur. These are supporting kernels, not completed resource-hull separations.

* `BoundedSelectorEval.lean` (8): literal terminating standard finite
  evaluator for NTerm/Formula. Bounded quantifiers enumerate the explicit
  numeric interval [0,t], never arbitrary strings. The `select` function
  searches the interval in increasing order and returns zero on failure;
  `select_min_or_default` proves its exact graph, including the dual
  interpretation at zero. `comp` outputs exactly b bits for comprehension
  (raw array, not yet trimmed canonical string).
* `BoundedFormulaCircuit.lean` (24): concrete finite arity circuit syntax
  constants, bit queries, negation, AND, OR with Fin-indexed children,
  correct for EVERY bounded formula under given numeric inputs and actual
  string lengths. String equality is explicitly checked by equal length
  and every coordinate. `compile_depth` bounds depth solely by fixed
  syntax; `compile_fan` gives an explicit symbolic fan-in bound built from
  +,* and fixed formula recursion on common unary magnitude B. For fixed
  formula this expression is polynomial in B; the tree node count is
  bounded by the geometric sum in fan-in and fixed depth (ordinary
  mathematical consequence, not a checked tree-node theorem here).
  `selectGate_correct` computes exact one-hot selector value using
  candidate witness and absence of any earlier witness, plus a separate
  zero-on-no-witness case. `selectGate_depth` uniform depth; `firstGate`
  is valid for every supplied numeric candidate, including out-of-range
  candidates (constant bound gate rejects them). `mux_correct`,
  `mux_depth`, `mux_fan` give explicit finite multiplexing using actual
  one-hot case tag circuits, not uncharged selectors. In a genuinely
  input-varying application, the tags for variable numeric tuples and
  lengths must actually be computed from earlier terms, the finite case
  enumeration and output widths accounted for, and circuits composed.
* `CoordinateSelector.lean` (6): `selected_witness` lifts the explicit
  minimum selector through the actual existing ultraproduct at supplied
  representative sequences; `omit_bounded` turns U-large failure of
  all admissible sequence representatives into omission of any represented
  ambient bounded witness. `common_avoidance` constructs a single genuine
  representative satisfying each countable requirement U-largely from
  finite-prefix consistency U-largely: choose the largest feasible prefix
  ≤ coordinate i, then a witness for that prefix; every fixed depth is
  reached U-largely. No false countable intersection of U sets or
  efficiency assertion about the external hard sequence.

The remaining central bridge is a genuine admitted circuit-term family
closed under exact finite selector/trimmed comprehension circuits and
required modular/trace grants, with resource bounds including numeric tag
realization, then the actual relevant finite lower bound and a named
target formula. The previous unrestricted choice hull is not yet a
computationally restricted hull. These lemmas eliminate an abstract
selector correctness premise and make finite-stage diagonalization
explicit; they do not establish any manuscript endpoint nonproof or a
Smolensky/circuit lower bound by themselves.
