# R2545 — independent native Extended Frege verifier and checked decoded calculus soundness

## Exact advance

D2538's actual marked EF stream (ordinary finite formula-line Hilbert/Frege+fresh extension calculus, not ER re-labeling) has been independently implemented in Lean 4.26.0. The complete large D2538 artifact is accepted, including all 132,706 canonical arena nodes and 206,513 ordinary proof lines, checked prior indices, substitutions, fresh extension gates, and paid expanded formula complexity. A kernel proof checks soundness of the **executable decoded formula-line verifier** on every finite accepted derivation, with exact 31 numbered Frege inference schemata and fresh extension valuations. The efficient ByteArray/hash-map arena checker and decoded formula-tree checker are distinct implementations sharing the same exact numbered rules. The theorem that successful efficient byte-checker runs translate to successful decoded formula-tree runs is not kernel-formalized in this cycle. We do not claim the full byte-level universal soundness theorem is complete.

## Physical checker

`EFNative2545.lean` defines a native executable cursor over literal bit bytes, using canonical unary bit-length/little-endian natural encoding and explicit final marker. It dispatches on the exact D2538 tags, reads bounded counts, canonical topological DAG nodes keyed by opcode and argument indices, tracks variable maxima and ordinary expanded tree sizes. It independently constructs the exact target via raw formula parse (3-bit tokens, one-based unary names, clause literal deduplication, numeric signed-literal canonical order; right-associated OR with False and conjunction with True). No external proof statements or Python truth checks are trusted.

For every line, verify actual formula identity, exact rule premise count and prior indices, explicit alphabetically ordered substitution IDs and max-variable bounds. Pattern instantiation looks up the unique arena entry. Fresh extension line requires z=n+1, existing signed operands and exactly z iff (a AND b). Its variable scope then advances. Sum expanded ordinary formula tree size is capped by (raw bits+proof bits+1)^3. Terminal must point to exact target node and cursor must consume complete marked stream. This checks actual syntactic membership in the same explicitly defined ordinary formula-line EF system, rather than semantically evaluating a purported theorem or treating ER as EF.

## Kernel theorem: decoded calculus

The same `rules` array (31 actual numbered compiled Pat schemata, not an externally assumed rule predicate) is used by both checker implementations. Lean proves all concrete rules Boolean valid by finite case analysis on ≤3 used substitution slots, then proves substitution truth in arbitrary formulas. The decoded `stepD` checker takes an ordinary expanded formula-line record, exact previous-line pointers, same rule ID, explicit substitution array and claimed result, checks prior formula identity (not just a propositional implication from premise truth), bounds, and extension freshness. `runD` iterates this checker. The theorem `stepD_preserves` proves an accepted step belongs to the specific inductive `Derives` calculus. `runD_preserves` iterates the proof.

For derivations from initial width base, Lean proves any assignment to original variables extends to one satisfying every proved formula, preserving evaluation of every formula bounded by the original width; when a fresh extension z iff a∧b is introduced, choose z's value accordingly. Inference steps use the actual finite-rule soundness theorem. This is not a soundness premise. If a final checked formula is ¬CNF, then no original valuation satisfies the literal CNF. `clause_eval` and `cnf_eval` connect ordinary disjunction/conjunction syntax exactly to satisfaction of the original literal list.

Principal theorem:

```lean
theorem checked_decoded_refutation {base t rs cs} {i : Nat}
    (h : runD (base,[]) rs = some t)
    (bound : maxVar (cnf cs) ≤ base)
    (hp : t.2[i]?=some (.neg (cnf cs))) (v : Nat → Bool) :
    ¬SatCNF v cs
```

Eleven printed audits, all clean, only propext and Quot.sound. No sorryAx. Explicit missing theorem: the concrete ByteArray/hash-map checker must be related to the above ordinary formula-tree checker by an inductive arena expansion/lookup correctness relation (efficient checker never materializes expanded trees). The matching rules and raw target are directly inspected, and replay checks the real artifact, but this is not yet the machine-checked bridge. Thus do not claim a complete internally verified LPV byte-level EF predicate or transport to unidentified archived EF numbering. No theorem in bare PV₁/S₂ of this soundness established.

## Controls and reproduction

Independently compiled Lean native executable accepts D2538's full literal raw m3 fixture exactly:

- raw 34,699 logical bits and actual EF proof 38,978,222 logical bits;
- 132,706 arena nodes, 206,513 Frege lines, 340 fresh extensions;
- total expanded formula tree size 64,845,150, matching D2538 independent Python result;
- native executable wall time about 3.3 seconds in this observed run (compilation additional);
- last bit truncated rejected; transit to the 7-bit raw empty-clause fixture rejected;
- separately generated small empty-clause 239-bit actual EF proof accepted (7 nodes, 6 lines, no extensions).

The two large input words are the original unchanged D2538 gzip artifacts, not duplicated. `replay.sh` recompiles exact Lean file and runs full/small/rejection controls. No new unconditional independence/BRCP result. The standard external rule-soundness argument is substantially strengthened by actual kernel theorem for decoded syntax and independent full physical verifier. No commit/push.
