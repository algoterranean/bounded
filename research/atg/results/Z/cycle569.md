# Z569 — exact conflicting-support component decomposition and row restriction

**Status: finite support-level component satisfiability equivalence,
explicit solution merge, and exact row restriction checked in Lean.**
This verifies PI214's core decomposition, not the existence of
good decompositions or satisfying choices for actual PV stages.

In `proofs/ConflictComponents.lean` an actual forbidden support
is a finite list of (row, required alternative) pairs. Avoiding a
support means having one concrete listed requirement falsified by a
row assignment. Two supports are compatible precisely when all
their requirements on the same row demand the same alternative.

- `shared_row_common` proves that if two cross-compatible
  components share a row, every support mentioning that row in
  either component uses one common required alternative. It is
  derived from their actual pairwise compatibility; no global
  disjoint-row premise is assumed.
- `override_kills` proves that fixing a mentioned row to an
  alternative different from its requirement eliminates that
  forbidden event. `override_unmentioned` proves that an event
  not mentioning the fixed row retains every existing falsifier.
  Thus fixing away a shared common requirement does not harm
  supports that omit the row.
- `restrictEvent` is the exact row-substitution operation: omit
  any forbidden event contradicted by the fixed row, otherwise
  delete its satisfied requirements on that row. A surviving empty
  support remains forbidden; it is not accidentally discarded.
  `restrictFamily_spec` proves exact avoidance equivalence for
  the actual finite residual support list after such a fixed choice.
  This handles singleton rows as well.

The central global merge uses a slightly stronger alternate proof
than shared-row preprocessing. Given genuine local satisfying
assignments for separate components, construct an actual finite
list of *requests* consisting of every locally falsified required
(row, alternative) pair, tagged by its originating component.
`requests_spec` proves exact request membership (not a guessed
row priority). For each row, take the local value of the first
request there; if no request exists use an independently
admissible fallback value.

- `merge_preserves_falsifier` proves this concrete merged
  assignment preserves **every** individual local falsifier. If
  the first request comes from the same component, the chosen
  value is its same local value. If the request comes from another
  component, compatibility of their two actual supports forces
  the same required alternative, so the other component's
  falsifying local value also falsifies this requirement.
- `merge_admissible` proves the merge never invents a domain value:
  it uses a supplied local assignment value or the fallback.
  `merge_avoids_all` proves simultaneous avoidance of every
  component's forbidden supports by this one assignment.
- `component_sat_iff` proves global support satisfiability is
  equivalent to each component separately satisfiable, when
  all supports in distinct components are cross-compatible and
  the row domains admit the supplied fallback assignment. It
  requires neither disjoint rows nor a second alternative at a
  shared row. The forward direction restricts a global solution;
  the reverse constructs the above merge. Choosing local
  existence witnesses uses classical choice, but the actual
  merge itself is an explicit finite request-list procedure.

The theorem therefore applies to any supplied partition into
connected components of the genuine contradictory-support graph
provided the cross-compatibility obligation is checked. Internal
supports in a component may contain arbitrary conflicts with
other local supports. The file does not compute the component
partition or the local solutions, and does not assert a small
separator/component size. `component_stage_valid` transfers
a merged support solution to a genuine ground-stage validity
predicate only under the independently verified complete-support
implication from actual admissible row choices and avoidance.
Sound-only support archives do not suffice for that positive
implication. The actual PV activation/Horn derivations, support
completeness, genuine bad-clock clauses and existence of local
solutions for every actual stage remain distinct obligations.
No standard-model replacement, arbitrary selector claim or
original endpoint nonproof is asserted.

Checked Lean 4.26.0 / Std, standalone:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/ConflictComponents.lean`.
Exit 0. `shared_row_common` has no axioms;
`restrictFamily_spec` reports `[propext, Quot.sound]`;
`merge_preserves_falsifier`, `component_sat_iff`, and
`component_stage_valid` report `[propext, Classical.choice, Quot.sound]`.
No sorry/custom axioms. Unused simp warnings only.
