# Paper I — Cycle 1042: actual common bounds and populated physical rows

Frozen source: `PaperIPrefixPopulate.lean`. SHA-256 `5baa25813c8b5eea6f58999cffe7ca6bbb81a02d86a03fa7d87255d98d54bf46`.
39 named theorems, pinned Lean 4.26.0 exit 0; the 39 lines of
`PAPER_I_PREFIX_POPULATE_AXIOMS.txt` use only Lean's ordinary
propext, Classical.choice, Quot.sound (or none), no sorryAx, no imported
project-specific new axioms. Cumulative named Paper I count 826, before
independent audit. Scope is model-relative and not restricted to standard finite numbers.

## New exact results
* `nodeRecord_existsI`, `row_index_realI`, `row_indicesI`,
  `rowRecord_existsI`: for every actual model row, use genuine bounded
  V0 quotient/remainder to find the node/slot pair or either final row;
  descriptor uniqueness is via actual gate-tree uniqueness, not external choice
  of a nonstandard finite array. Idle, root assertion, and final tautology have
  their actual records. Every field agrees with that selected record.
* `mspec_arg_boundI`, `common_gate_allI`, `gate_smallI`,
  `rowChoice_smallI`, `common_len_boundI`,
  `common_field_boundsI`, `rowRecord_commonI`: choose
  U=W+(B+1)^d+B+8, N=U+2+U^2,
  L=(5+N)+(U(N+3)+U^3)+6, D=L+N+U. All gate source/stride/count
  parameters fit U (under MWell), all eight actual descriptor fields fit D,
  and the genuine prefix-length and padding arithmetic exists. In particular
  no circular assumed capacity condition remains for the actual row table.
* Model powers, `mterm_degree_boundI`, `mWell_monoI`,
  `expandM_wellI`: for all actual numeric environments, all input lengths and
  trace length bounded by A>=2, the branching bound B=A^fanDegree(p)
  suffices throughout the old-language formula tree. The exponent and depth
  are fixed natural syntax constants, even for nonstandard branch extents.
  This is a model polynomial expression, not a standard-only computation.
* `tableModel_existsI`, `populated_fieldI`, `rowToken_populatedI`,
  `all_rows_populatedI`: actual marked table string by the already checked
  literal bounded comprehension; every row token relation is exact and total,
  single-valued on its entire coordinate range.
* `emitted_populated_modelI`: actual marked raw word (literal emitter), with
  exact physical row literal-hit iff selected signed record under the two
  reserved false bits, in arbitrary V0 models.
* `formula_physical_rows_forwardI`: genuinely represented full shifted
  marked assignment from actual formula truth, any no-string-equality bounded
  formula p in the four-input static environment used by the native compiler.
  Thus applies to both native formulas, whose NoSE property was already kernel
  verified. Actual trace bits preserved, both reserved variables false, and
  every physical regular record has a raw sign/stroke/terminator literal hit,
  including positive root unit and final width tautology.
* `physical_units_exactI`: exact actual 3-bit raw token codes of the fixed
  11-token preamble (the two reserved false-unit clauses).

## Remaining
The forward theorem does not yet assert whole native RawParser validity or
greatest-name assignment width. The local physical-clause verification is
exact, but a single global bounded raw-CNF verifier syntax and its proof of
grammar/width/marker and unit conditions remain. Reverse direction from
arbitrary actual satisfying assignments to all signed gate equations, then
actual marker agreement in the projected trace and old-language trace formula,
is not yet formalized. Full independence proof, BIP switching, and general
conventional complexity independence remain distinct unformalized obligations.
