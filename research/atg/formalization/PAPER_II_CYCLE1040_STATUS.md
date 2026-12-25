# Cycle1040: real dynamic positive verifier
PaperIIDynamicVerifier (50) and PaperIIDynamicPositive (11) compile with
pinned Lean 4.26.0, all theorem axioms recorded in the matching audits.
Cumulative Paper II after this cycle: 703.

The constant native decision table has 845 live states and 972 actual
rows/state. It contains neither the queried CNF nor the runtime witness.
It reads the actual generated assignment on physical tape one; paired
heads on tape one and marker tape two track the unary literal index.
Finite control stores the last scanned trit, polarity, clause hit,
max-width attained flag, three-bit token phase. At every resetting token
it performs an actual paired rewind, and at physical EOF it interprets
the virtual formula marker exactly as rawV. Final input/assignment heads
are at their origins; the marker is genuinely erased; all other tapes
remain blank. The actual verifier's true first terminal accepts exactly
the original RawParser semantics on all valid/malformed payloads.
`runtime_verifies`, `verifyTime_bound`, `terminal_layout` prove this
without literal assignment or output assumptions.

`DynamicPositive.positive_compilation` physically splices the normalized
any-terminating-source witness producer and the constant runtime verifier:
the code depends on source description and literal input x only, actual
witness appears at runtime, both true terminal labels, genuine failed
cleanup layout, and actual first terminal are verified. `stage_ready`,
`candidate_exact` discharge G/h runtime normalized generator and
positive-checker semantics/physical readiness for the original dynamic
stage, leaving arbitrary negative checker R as an explicit separate
native source premise. The source class adequacy and final model closure
remain separate obligations.
