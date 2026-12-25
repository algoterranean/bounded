# Z577 — checked binary-constructor cancellation and positive log-depth cycles

**Claim.** In the standard natural-number interpretation of the binary constructors, finite relative word equations admit exact outer-bit cancellation. Positive-base solutions of a connected system must admit a signed integer log-depth potential. A cyclic collection of actual constructor equations with nonzero sum of edge offsets is inconsistent in that interpretation.

**Implementation:** `proofs/ConstructorWords.lean` (Lean 4.26.0, Std). Outer-most/last-appended bit is first in the word. The interpretation is `bit b n = 2n + b`, `word (b::u) n = bit b (word u n)`.

- `bit_injective`: equality of two constructor images forces both bit equality and input equality, including zero. `word_append`: word concatenation exactly composes the two natural functions. `word_injective`: cancellation of a common whole word.
- `aligned_iff`: for |u| ≤ |v|, word u m = word v n iff there exists r with v = u ++ r and m = word r n. This checks every common outer bit rather than assuming a matched prefix; in ordinary chronological bit notation this is suffix alignment. No positivity is required for cancellation.
- `bit_positive`, `word_positive`: positive bases remain positive.
- `bit_log2`: for n>0, log₂(bit b n) = log₂(n)+1. Uses the actual Nat.log2 characterization by dyadic inequalities; not a separately assumed length axiom. `word_log2`: exact increment |u| for general words on positive bases.
- `edge_offset`: for word u m = word v n, m,n>0, (log₂ m : Int) − (log₂ n : Int) = |v|−|u|. `no_distinct_self_equation`: at a positive base n, equal evaluations of two words imply the words themselves are identical.
- `validChain` records actual local word equalities, both endpoints positive, and the next base on every edge. `path_offsets` proves by induction that the signed sum of all edge offsets equals the endpoint log-depth difference. `nonzero_cycle_unsat`: if its sum is nonzero, no such valid chain can return to its starting base. This does not assume the telescoping identity as input.

Checked with:

```sh
pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean research/atg/proofs/ConstructorWords.lean
```

Exit 0. `#print axioms` for bit_injective, aligned_iff, word_log2, edge_offset, no_distinct_self_equation, nonzero_cycle_unsat reports only `[propext, Quot.sound]`. No sorry/custom axioms.

**Scope.** Exact finite standard-natural constructor subfragment relevant to PI215 and L564, including actual arithmetic semantics and a checkable necessary graph consistency obstruction. A zero cycle sum is only a necessary condition, not asserted sufficient for bit alignment, arbitrary disequalities, length guards, pinned constants, other PV functions or full bad-stage compatibility. The cycle theorem does not establish a standard positive realization of the entire diagram or any native PV proof/independence result.
