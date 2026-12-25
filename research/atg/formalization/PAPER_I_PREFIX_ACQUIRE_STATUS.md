# Paper I Cycle1037 — actual native prefix gate acquisition

Frozen source `PaperIPrefixAcquire.lean`: SHA-256
`084aa17826dbd53217921c026770e4863e6c35f16928fffef6f1a58a1a34ccf2`.
**47 new named theorem proofs**, 522 total across Paper I modules.
Pinned Lean 4.26.0 compiled cleanly; all 47 theorem axiom sets printed in
`PAPER_I_PREFIX_ACQUIRE_AXIOMS.txt`. No warning, error, sorryAx, or
project-specific axioms. Dependency: Cycle1036 PaperIPrefixRecord plus
unchanged prior dependencies.

## Verified milestones
- `knownT_exact`: actual native old-language numeric terms use the trace's
  physical length as a numeric parameter; unknown trace bits are not supplied
  to the compiler. Known machine and input retain their raw-string indices.
- `acquire_exact`: exact standard semantic equivalence of the explicit
  bounded formula `acquire` to node gate tag/source/fan-in/stride in the
  actual earlier expansion tree. Includes arbitrary bounded quantifier
  children and actual address progression, conjunction/disjunction,
  implication as NOT/OR, fixed truth atoms and variable trace-bit atoms.
  `native_NoSE` verifies absence of string equality in both original
  native formulas, so the restricted syntax theorem covers them as written.
  `spec_bounds` proves all acquired nodes lie in their reserved interval
  and the five-valued-plus-zero tags, fan-in, source, stride fit explicit
  bounds when the expansion is well formed.
- `gate_record_cnf`: all fixed B+2 slots of each actual Tseitin gate
  are exact SAT constraints under shifted variable names and the forced
  false dummy 0; unused slots emit a negative dummy unit. Covers zero
  fan-in. `gateCheck_compile`, `acquired_slots_exact`: all acquired
  gate-node constraints are exactly equivalent to prior actual Tseitin
  compile. `acquired_native_trace` establishes the standard equivalence
  of all actual fixed-slot gate constraints plus root truth and dummy
  false to actual checked packed native trace existence for legal marked
  codes; valid for *any* sufficient common fanout bound B and fixed native
  syntax depth, not only each prefix's individual fanout.
- `field_formula_exact`: exact standard canonical descriptor-field
  formula for actual clause record and its 3/4-token false padding.
  The padding is unique with b<3, using the already verified triangular
  arithmetic identity rather than a prefix count.
- `native_table_v0_exists`: explicit bounded syntax
  `nativeTableFormula` with original machine/input strings, numeric
  sizes, fixed syntax depth, bounded node queries, row slots, arithmetic
  progression clauses, canonical padding queries, root constraint,
  highest-name tautology and marker. Every literal V0 model has an output
  string of the exact polynomial marker length, and its coordinates
  satisfy this actual formula; no W or gate table supplied and no
  general counting/circuit closure assumption. This is a semantic
  consequence of actual V0 comprehension and basic length axioms.

## Boundary
The exact standard correctness of recursive gate acquisition, the standalone
canonical descriptor field formula, and all actual fixed-slot clause
constraints is kernel-checked. The combined full-table coordinate equivalence
of `rowFieldRel/nativeTableFormula` to `tableWire`, including uniqueness and
existence of each one-hot descriptor in arbitrary V0 model arithmetic, is
still an explicit remaining obligation. So is transfer through the raw
emitter and internal SAT/trace equivalence in arbitrary V0/common-T cuts.
The construction of the marked table string itself (with explicit coordinate
condition) is verified; it does not by itself establish its semantic
well-formedness in all models. No claim of complete headline independence,
formal switching lemma, or model-theoretic separation. Next loop should
complete this table assembly and model-relative clause semantics, then build
whole raw compiler and SAT equivalence.
