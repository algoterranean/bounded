# X209 · A batch costs at most one additional long pair in the advice

Cycle 209, X for PI and A. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim template](../../baseline/Track_A/CLAIM_TEMPLATE.md). External v1 with full marked table, unrestricted positive words, two original work tapes and any satisfying output by the inclusive square. No hardness premise or novelty claim.

## X209a · Independent audit of review §3

Pass. Many is equivalent to a deterministic FP/poly algorithm which, given any valid table e and unary k ≥ 1, returns k witnessed errors on pairwise distinct raw formulas. A mismatch of these two existence assertions falsifies this. The reverse direction is the output bound. The proof below gives the forward implication with stronger advice accounting. Closest precedents are [PI-81](../../proofs/ascent57.md) for one error and [A69b](../A/cycle69.md) for one short pair in the advice. The new step is to change the number of requested errors inside one column while keeping the number of tagged copies fixed. Compare [Chen et al., Definition 1.1 and p. 4](https://theoretics.episciences.org/12881/pdf#page=3) where refuters can depend on the algorithm and receive a length. This is a different quantifier order.

## X209b · Advice for a rectangle

Proposed strengthening for independent review. Fix M,K ≥ 1 and H ≥ 0. Suppose **every** valid table of marked length ≤M has K distinct errors at raw formula lengths ≤H. There is one deterministic external procedure running in time polynomial in M+K+H, given these unary bounds, using common advice of either

* O((M+1)²) bits of table labels and control data, or
* O(M+log(K+1)+H+1) bits including at most **one** positive error pair through H.

For **every** such input table the procedure returns K distinct errors. Outputs need not respect H, but have length polynomial in M+K+H. In the second case all input tables can receive exactly the same batch. A family satisfying the premise for which these bounds fail for every procedure would refute the statement.

Use all valid tables through M as rows and also as columns. There are fewer than 2^(M+1). For a column v, and 1 ≤ j ≤ K, make K distinct versions of the formula requesting j verified failures of v through H, pairwise distinct by raw formula. Use [PI-118](../../proofs/unknown95.md)'s gate construction with j padded witness slots and length fields, all pairwise checks and K different terminal tautologies on one common fresh name. The final clause contains both signs and a fixed-width sign string for the version. Thus every solution decodes, and any j witnessed failures through H extend deterministically to solutions of **all K** versions. No solver for v is needed to build the formulas. Row u covers column v at level j if u solves at least one version on its own native clock.

First use level K. Greedily select a row covering at least half the surviving columns, deleting its wins. Exhaustion takes ≤ M+1 rows. Simulate those advised rows on the input column, check their outputs and decode a successful one. If stuck with survivors, sample M+1 surviving columns uniformly with replacement. Each fixed row covers all samples with probability less than 2^−(M+1). A union bound gives a list on which every row misses all K versions of at least one listed column.

If each listed column has some covering row (any row, even a previously considered one), store these label pairs. Obtain a solution of each listed query by simulating its row and use the decoded witnesses to regenerate all K assignments. Treat the input table as a row and locate a listed column on which it has no success. Return that query's K witnessed versions. These may be much longer than H.

Otherwise take just one listed v uncovered by **all** rows at level K. Let j be the greatest level below K covered by any row for v, treating 0 as trivially covered. Record v, j, and if j>0 one row achieving it. Use the first successful version of that row to fix j witnessed errors of v. For j=0 use the empty list. The premise guarantees one further witnessed error through H with formula outside that list. Store just that pair, of length ≤3H+O(1). Recompute the very same j witnesses on demand. The augmented tuple solves level j+1. By maximality and failure at K, **no** row solves any of its K versions. Return those K versions and recomputed assignments. No nesting or monotonicity of the coverage matrices is needed.

All columns and rows are padded labels of O(M+1) bits. Level and length tags fit the stated budgets. An empty domain is vacuous. With total input length N, use M=K=N and one H=p(2N) for a monotone polynomial p witnessing Many. Truncate to k outputs after the selection. This avoids a separate advice charge for each split. Invalid inputs can use a default. All query construction, table lookup, final-update verification, regeneration and resets are external polynomial work. There is no native simulation slowdown claim. When p dominates N², this removes the multiplicative K charge for long pairs from the direct advice bound. It neither improves the raw horizon in Many nor produces a uniform choice of advice.

## Grant comparison and audit

| Grant | Consequence | Missing implication |
|---|---|---|
| PV₁-verified batch selector | At k=1 a verified first selector. Even a candidate externally correct on every standard batch can be wrapped with a PV check and this verified batch fallback, reproducing the candidate on standard inputs by the argument of [L197b](../L/cycle197.md). | A contradiction using internal correctness beyond the possible standard reply pattern. |
| Uniform FP batches | Deterministic access to errors on the chosen tables. | A way to encode and solve arbitrary seeds using the actual choices. [D5-C](../D/cycle5.md)'s certificate consequence for all legal histories is insufficient. |
| Many | The nonuniform selector above. | Even advice generation remains unpaid. No implication from P ≠ NP to the absence of this advice is used. |

Audit the last branch at j=0 and K−1, the same selection rule for the advised row when fixing the extra pair, and the distinction between the K outer versions and j+1 inner slots. For an exhaustive control of the cardinality step run Python 3.

```python
for K in range(1,13):
    for mask in range(1 << (K-1)):
        j = mask.bit_length()
        assert j < K and not (mask >> j & 1)
        assert not j or mask >> (j-1) & 1
print("4095 level patterns")
```

The test only checks maximality. The next question is whether a single actual FP refuter can supply the extra fresh pair **through H**, given the short reconstruction of the earlier list. Applying a first refuter to a large patch can exceed H, even when the original H witnesses Many.
