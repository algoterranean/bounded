# Cycle 1083 — literal bounded gate-to-sparse point compiler

**Status:** seven new Lean modules, 33 named proved theorems. All recompiled from the final source with pinned Lean 4.26.0. This extends the exact rectangular copy compiler of C1082; it no longer takes an already constructed homogeneous row system as source.

## Actual source syntax and reduction

The source consists of four actual old-language strings: three one-hot operand/target tables indexed by (row, coordinate), one binary operation tag table. Each legal row is either AND (two monomials (x_a x_b+x_c^2=0)) or XOR (three monomials (x_a^2+x_b^2+x_c^2=0)). Coordinates are actual model numbers, including the normalized chart 0. Repeated operands are permitted; the row-slot address is distinct from the wire. No source evaluation function is assumed.

- **GateEmit1083** (5): bounded comprehension emits actual marked coefficient word; exact address bounds and coefficient bit iff the selected actual operands and operation. No supplied coefficient compiler.
- **GateLegal1083** (4): generated source row slots unique and ≤3 distinct coordinates per row in EVERY bare V0 model, without occurrence counting.
- **GateSem1083** (4): literal slot truth, row truth and satisfaction equivalent to the actual per-row Boolean AND/XOR equations. `uniform_gate_sparse_reduction` constructs the sparse target using C1082 and proves exact witness equivalence.
- **GatePin1083** (3): actual bounded-comprehension extension of descriptor tables by two rows of explicit PIN operations, with exact coverage of every old/new row. Zero wire z is forced by z⊕z=z; target t is forced true by t⊕chart=z.
- **GatePinBridge1083** (7): proves actual descriptor construction, well-formedness, exact old/new row semantics, genuine pinning witness equivalence and sparse rank reduction. No zero/true promise is assumed of assignment; it is forced by appended rows.
- **GateFormula1083** (5): actual old-language bounded `gateWFFormula` and `gateWitnessFormula`, FullFormula `gateOnly`, and pinned FullFormula `pinnedOnly` with exact model semantics. Headline `literal_pinned_sparse_reduction` starts with satisfaction of literal source well-formedness and ends with exact Holds equivalence of literal source pinned witness sentence and target sparse rank-only sentence. Output geometry constructed inside arbitrary bare V0.
- **GateNormalize1083** (5): exact finite normalization of every existing C1080 `GateEquation` into AND/XOR rows, including input guards, constants, copy, negation and fixed equalities; one zero pin. The actual C1080 LOC allocation is always feasible in this two-operation finite language, and every normalized true-chart witness extracts a genuine local optimum. `loc_binary_witness` iff for each candidate; `loc_binary_totality` existence for every finite LOC input.

## Exact scope and limits

The target uses the literal sparse rank coefficient-word promise (≤3 monomials, distinct coordinates and equations per coordinate); there is no arbitrary factor witness, count oracle, or extra model closure. In an arbitrary V0 model we now construct the complete geometric target from a *supplied literal gate descriptor*, force the target output, and transfer its exact FullFormula witness truth both directions.

This does **not** establish that all such pinned descriptors are feasible: arbitrary pinned descriptors include contradictory circuits. The finite actual LOC family is standard-true by the above theorem, but the remaining gap for a proof-theoretic PLS theorem is the internal bounded compilation/interpretation of N,C source circuit descriptors, their disjoint concatenation with N feeding the second C copy, and the comparator/mux normalization tail into the literal gate descriptor format. C1080 proves that allocation at ordinary finite typed level; C1083 proves the geometric compiler for supplied literal descriptors in every V0 model. These interfaces are adjacent but must not be confused with a completed native PLS-to-sparse reduction.

No new unconditional independence claim, no P vs NP claim, no T₂¹/PV₁ completeness statement. No unrestricted feasibility-totality claim (C1082 counterexample stays valid). This cycle's strongest output is actual literal bounded model compiler, not a new numerical rank lower bound or independent geometry sentence.

## Audit

The pinned compiler replayed each of the seven files from exact final source; `PAPER_IV_BALANCED_AXIOMS_1083.txt` records named theorem dependencies. All source is append-only. No previous theorem files changed.
