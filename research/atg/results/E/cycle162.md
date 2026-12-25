# E162 · A mean rank allowance for coupled work tapes

Cycle 162. E for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive Q, arbitrary verifying answers. No separation assumption or novelty claim.

## E162a · Independent audit

I pass [G160b](../G/cycle160.md), [X160c](../X/cycle160.md) and [D161b](../D/cycle161.md) under their stated hypotheses. Corrections to the record size, loss of an old success or a noncausal observation would refute the corresponding check.

* G160. Since u≥i+1−B on a discovering move, a new nonjump requires i+1−f(i)≤B. This gives the global bound even after arbitrary intervening reversals. An evicted record is entirely on one side of the cut, so adding the orientation and the initial deficit to the jump mask determines all its relative U addresses. Outside the block these require at most 6B+4 trits, plus zero flags with polynomially many positions. For the original count 6·2^40·3^300<3^327 and 2^1000<3^631. Including the .001L nonjump charge leaves ample space in .975L. The d+2 crossings of d edges plus halt cost exactly Q.
* X160. Retaining a recommendation requires its actual scan, matching prefix, suffix, width and descriptor mask. An off-list old success needs only the correctness of this specific offer. Conversely an earlier retained offer on B verifies there by the extra comparison descriptors. A later timely offer proves the earlier one timely by monotonicity of elapsed time plus remaining emission cost, including empty acceptance. The product controller observes only simulated actions until the first retained match. The distinguishing terminal on the second pass in the supplied example is available as e's pending state, without charging an identifying state to the passive controller.
* D161. The first scan of data at L+1 is preceded by a deterministic history on the L-bit prefix, since no earlier observation could have inspected the new cell. Load the selected controller state by lookup and issue its transition on that scan. Short terminals remain separate. The classwise tests need a sum of state counts. Inside a class the two simultaneous observers use a polynomial product for each fixed c. Each descriptor adds at most 2M masks beyond the initial one per possible survivor set, even with revisits. Removing redundant candidate rows until every remaining row has a private target yields the identity submatrix. The argument allows the rich targets to depend on the assignments.

## E162b · Mixed matrix ranks and occasional extra trits

For every e,k,B as in G160b, take L a sufficiently large multiple of 6000 of logarithmic order with L≥10000B. Retain |u−v|≤B throughout a halting run. At each actual eviction impose only these data conditions.

1. In the V record of length L the third trit outside a fixed pair including blank occurs at most floor(L/50000) times.
2. For the aligned discrepancy U−V modulo three, the arithmetic mean of the ranks of its 1000-trit chunks as 25 by 40 matrices is ≤5.7. One common invertible recoding from the same [PI-144](../../proofs/learn135.md) family is allowed before computing these ranks.

Then [A159c](../A/cycle159.md) preserves that answer and verdict with one update saved per disjoint 50 silent nonhalting steps as there. There is no rank test on intermediate edits. Excess record count or a violation of A159c's gain with these explicit hypotheses would refute the result.

**Counting proof.** A rank r matrix is the product of a full-column and a full-row rank matrix through dimension r, with exactly |GL(r,3)| such factorizations per matrix by the possible bases of the image. Since the finite product of 1−3^(−i) for 1≤i≤r is at least 1−Σ3^(−i)>1/2, there are fewer than 2·3^(r(65−r)) matrices. For integer r, (r−5)(r−6)≥0, so r(65−r)≤30+54r. Over all chunks the matrix exponent is at most .3378L. Rank choices and the factor two add less than .004L since 52<3^4.

Use ≤2^L binary words and a mask with at most L/50000 positions for V. The binomial bound from G160b costs ≤(L+1)3^(.00022L) choices for this mask since 3·50000<3^11. With G160b's nonjump mask, overhang and polynomial factors this totals

    poly(L) · 3^((.631 + .00022 + .3378 + .004 + .001 + .0006)L + 4)
    = poly(L) · 3^(.97462 L + 4) ≤ 3^(.975 L).

Compile by enumerating candidate records as in G160b. Every recoding gives one admissible family member. A159c stores the selected versions without extra native steps. Only the eviction descriptions change. The logarithmic raw windows, polynomial control count and all marked widths and 36 scan rows are included as there. The bounds concern actual chronological records. No storage lower bound for unrelated implementations follows.

**Strict example.** Adapt [E149a](cycle149.md)'s sweeps as in G160b, with both work heads traveling together. Put (V,U)=(0,1) at the origins. At data site 1 put (2,2). At sites 41j for j from 1 to 24 put (1,0). Else copy the data bit to both works. The exceptions use a fixed finite counter on the first sweep. Both preserve every later scan. Detect the origin by the ordered pair (0,1) alone, moving left once on each subsequent sentinel departure until the origin and flagging the final pass there. The untouched turn site is blank on both works. This still succeeds at Q on all sufficiently long tag repetitions with one final bit. Both tapes use all three trits. Once the first record is evicted, its first chunk has rank 25 because its only nonzero entries are the full diagonal. Every other chunk has rank zero. The mean passes for large L. Even swapping work designations cannot satisfy G160b's binary premise. This separates the tests on actual traces and does not remove the alignment condition or establish PB ⇒ Many. Next test whether the same budget can serve a rare unencodable record by paying only for the displacement to available slack.

**Finite control.** Python 3 checks the rank count and four-chunk envelope only. Expected E162 14950.

```python
for r in range(26):
    a=b=1
    for j in range(r):
        a*=(3**25-3**j)*(3**40-3**j)
        b*=3**r-3**j
    assert a%b==0 and a//b < 2*3**(r*(65-r))
    assert r*(65-r) <= 30+54*r
n=0
for a in range(26):
 for b in range(26):
    for c in range(26):
        for d in range(26):
            if 10*(a+b+c+d)<=4*57:
                assert sum(r*(65-r) for r in (a,b,c,d))<=4*338
                n+=1
print("E162",n)
```
