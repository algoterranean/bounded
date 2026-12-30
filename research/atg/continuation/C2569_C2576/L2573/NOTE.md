# L2573 — independent numeric Boolean checker graphs for the actual native SAT decision predicates

## Main verified advance

The original historical SAT formula is now equivalent in arbitrary pure PA models to NumericD, a no-bad-input statement in terms of independently compiled arithmetic Boolean checker graphs for the actual original valid-code, marker, raw CNF/assignment, first-terminal-record, and paid-clock predicates. This is not a standard-model truth equivalence.

### Deterministic checker semantics
- BoolScan2573.scanBody_eval, scan_exists, scan_unique: literal arithmetic beta history for a linear scan of deterministic Boolean child graph results. Actual internal scan accumulator starts at zero and updates as OR of previous accumulator and child value. For every possibly nonstandard internal scan bound, pure PA induction proves existence; literal induction proves uniqueness.
- ScanMeaning2573.scan_meaning, scan_graph_total_unique: exact scan recurrence iff some row's actual graph is true, with arbitrary internal parameters. The Boolean accumulator invariant is derived by literal PA induction.
- BoolGraph2573.scan_bool_eval: a Boolean-valued child checker yields an exact Boolean numeric graph for the existential scan. No assumption of a truth oracle for the scan: all returned numerical row values and state transitions are independently certified.
- BoundedChecker2573: independent compiler over the actual bounded Formula syntax. Leaves evaluate arithmetic term/equality/order/bit graphs, Boolean nodes combine child outputs, bounded quantifiers execute the explicit numerical scan (universal via complement of a counterexample scan).
- CheckExact2573.checker_exact and checker_total_unique: for every actual bounded formula, arbitrary internal numeric/string environments and PA carrier, the compiled Boolean checker is total, single-valued and agrees exactly with the original bounded syntax. This removes direct reliance on evaluating the quantifier semantics for the checker algorithm, using instead the actual recursion graph.
- NativeChecks2573.rawCheck_exact, staticCheck_exact, terminalCheck_exact, clockCheck_exact: concrete wrappers with the original actual formulas, parameters and raw input/code/record fields, not a new surrogate SAT language. numericD_exact: literal historical PA_TDec iff NumericD, meaning exists code and positive degree, valid static verifier, and no NumericBad input. NumericBad uses the new independent Boolean verifier/checker graphs.

## Exact scope and remaining ordinary-machine gap

The local bounded verifier predicates have independent Boolean numeric operational graphs with primitive-recursive linear scans, not merely standard truth equivalence. The full NumericBad property still includes witness/trace existence or nonexistence, and is deliberately not claimed yet as a total primitive-recursive predicate. Additional work is needed to prove explicit internal numeric bounds on witness/search records and to relate the historical native machine grammar to an independently implemented conventional TM operational semantics. A new PA-positive model and PA independence have not been established.

The actual PA model interpretation and actual binary proof calculus satisfaction from L2517–L2565 are unchanged. No additional complexity premise is introduced here.

## Rebuild

Fresh exact restored prior L2517+L2525 19-module replay, plus prior NativePA2533 used for actual arbitrary PA marked guard and named semantics. Replay new modules in order BoolScan2573, ScanMeaning2573, BoolGraph2573, BoundedChecker2573, CheckExact2573, NativeChecks2573, RawBound2573. Lean 4.26.0, pinned archive/Mathlib. No commit/push.

## Exact assignment bound (PASS)

RawBound2573.ordinary_assignment_bound directly extracts from the original verifier syntax (including empty-word branch) that any accepted marked assignment has canonical bit length ≤ input marked length+2. numeric_sat_bounded therefore exactly restricts the NumericSat witness quantifier to this explicit internal bit-length bound. The next step is to convert that bit length to the numeric power-of-two bound and similarly bound native code/terminal record search. No full PR Bad conclusion is asserted.
