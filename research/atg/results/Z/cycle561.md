# Z561 — exact finite choice counting, conditional selection and compatible-event coupling

**Status: Lean-checked finite product-space counting, conditional
expectation existence, and the lopsided conditional inequality used by
PI213.** No general LLL proof or claim of suitable probability
parameters for actual PV ground stages is made.

In `proofs/ConditionalChoice.lean` choices are an actual finite
Cartesian list of worlds obtained by selecting one alternative per
supplied row. Row alphabet sizes may differ. A coherent forbidden
support event is represented by an optional required alternative for
each row (None means unrestricted). The theorem assumes the actual
support extraction has discharged incompatible repeated-row constraints;
it does not freely drop such constraints.

**Exact count and conditional first choices.**

- `worlds_length` proves the exact Cartesian count, the product of
  row lengths. `filter_worlds` proves equality of the actual event
  sublist and the Cartesian list of independently restricted rows:
  each specified row is filtered to its required value. Thus
  `eventCount_exact` checks the event count exactly. For a distinct
  row containing the required alternative, `fixed_choice_length`
  proves it has one retained choice. With positive denominator the
  resulting probability is the product of the reciprocal sizes of
  fixed rows, not an assumed independence axiom.
- For any nonnegative integer cost on complete worlds,
  `first_choice_total` derives the exact partition of total cost
  across alternative first-row choices. `below_average` proves that
  if total cost is strictly below the number of worlds times a
  threshold, one actual choice has lower cost. `greedy_zero_world`
  inducts over rows: if total cost is strictly below the world count,
  one can repeatedly fix a first choice preserving this inequality,
  until obtaining a zero-cost world.
- Counting violated forbidden events as the cost,
  `total_violations` proves by finite double summation that the total
  cost equals the sum of exact event counts. Thus
  `support_union_bound` derives that total forbidden-event count
  (<\#\text{worlds}) suffices to avoid every event, even when the
  events overlap or are dependent. `conditional_stage_choice`
  transfers that outcome to a genuine admissibility predicate only
  under the explicitly supplied implication from complete support
  avoidance to validity.

**Compatible-event lopsided conditioning.**

Two supports are compatible if whenever they both prescribe a row,
they prescribe the same alternative. The actual `force` map sets
the prescribed rows and leaves all others unchanged.

- `compatible_force_preserves` proves a satisfied compatible event
  cannot be destroyed by forcing another event. Consequently
  `compatible_avoidance_monotone` proves avoiding a family of
  compatible events after forcing implies avoiding that family before
  forcing.
- `force_total` proves the exact uniform forcing pushforward:
  if row alternatives are distinct and every prescribed value is
  admissible, the sum of any integer cost after forcing is
  (F\) times its sum on the restricted Cartesian list, where
  (F) is the product of all full row sizes at prescribed
  coordinates. This is derived recursively by first-choice
  conditioning, not inferred from symmetry of unspecified worlds.
  `force_worlds_count` specializes it to total world counts.
- Let (T) be the full world count, (T_p) the count satisfying
  support (p), (A) the count avoiding a supplied family of
  compatible supports, and (A_p) the corresponding avoidance
  count among worlds satisfying (p). `compatible_conditioning`
  proves the cross-multiplied inequality
  [
  A_p T\le A T_p.
  ]
  When the relevant denominators are positive this is
  (\Pr(\mathrm{avoid}\mid p)\le\Pr(\mathrm{avoid})), or
  equivalently by Bayes
  (\Pr(p\mid\mathrm{avoid})\le\Pr(p)).
  This is exactly the finite lopsided direction for a
  dependency graph whose edges connect incompatible partial
  assignments. It does not apply the same inequality to an
  incompatible support.

The conditional inequality is an ingredient of PI213's LLL criterion,
not a formalization of the Lovász local lemma or its rational witness
parameters. The exact first-choice proof gives a simpler union-bound
route when that numerical hypothesis holds. Neither proof establishes
that the actual finite ground PV diagrams satisfy those count
conditions. Actual row construction, complete bounded support
provenance, equality/congruence activation constraints, faithful
formula choices, and the interpretation of every avoided event as a
genuine ground-stage consistency certificate remain explicit
application obligations. No standard-model assignment, arbitrary
selector semantics, or endpoint nonproof is asserted.

Checked Lean 4.26.0 / Std, standalone:
`pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/ConditionalChoice.lean`.
Exit 0. `compatible_force_preserves` and
`compatible_avoidance_monotone` use `[propext]`;
`greedy_zero_world`, `support_union_bound` and
`conditional_stage_choice` use `[propext, Quot.sound]`;
`eventCount_exact`, `force_total` and `compatible_conditioning`
use `[propext, Classical.choice, Quot.sound]`.
No sorry/custom axioms. Unused section-variable/simp linter warnings
only.
