# C1085 — actual bounded comparator source allocation and sparse compiler

Owner PASS: eight new modules, 46 theorem declarations, pinned Lean 4.26.0. No previous source modified.

The literal cost selector table supplies C's output coordinate for each little-endian cost index i<w; the candidate bit is from C block 2 and current from C block 1. The strict improvement predicate is candidate<current. In every bare V0 model, the compiler allocates fresh state/aux wires at D+4*i+j (D=old dimension) and gate rows at m+1+4*i+j. The low-to-high recurrence uses four gates: d=a XOR b; e=b XOR old; f=d AND e; next=old XOR f. State zero and final state w are both forced false by self-XOR rows; actual tag j=2 is AND. Exact dimensions D+4*w+1 and rows m+4*w+2; all row cases covered by bounded quotient-remainder induction. No comparator descriptor is supplied.

- CmpEmit1085 (3): literal bounded-comprehension operand and tag arrays, exact semantics.
- CmpAddress1085 (12): exact dimension, initial/final/tail addresses and row coverage.
- CmpExact1085 (9): exact coefficient-source operand table and tag semantics.
- CmpWF1085 (6): actual selected coordinate and row recipe uniqueness, gate descriptor WF.
- CmpSem1085 (6): exact local four-gate semantics, init/final false, old checks preserved, witness iff.
- CmpBridge1085 (3): literal CostWF formula, actual uniform comparator and rank-only transfer.
- LOCCompiler1085 (5): actual full padded N,C,C plus current/candidate links, comparator, global zero pin, coefficient word and sparse rank target; exact iff with enlarged witness, old linked gates, comparator trace, zero bit false.
- CmpFill1085 (2): actual marker-safe enlarged witness construction using a supplied old assignment, prefix state and selected cost strings. All old coordinate bits preserved, exact state and three auxiliary readbacks proved under arbitrary bare V0.

Separate C1085 teams proved cost collection, prefix lexicographic recurrence and padding/projection. This source compiler and fill are exact, not an external semantic-composition premise. The true LOC statement still requires the combined complete local-optimum witness interpretation (including source evaluation/decoding under the exact standard source conventions). Do not claim unconditional independence or full PLS completeness merely from the generic pinned circuit reduction. The final direct comparator-false condition is the no-improving-neighbor predicate; a mux is not needed for that encoding; equivalence with normalized fixed point uses the separate actual deterministic cost relation as appropriate.

Final theorem names `internal_loc_comparator_sparse`, `cmp_witness_iff`, and `fill_exists`. All named theorems are included in the axiom sidecar, SHA manifest verifies files.
