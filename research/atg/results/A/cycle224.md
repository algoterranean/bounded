# A224 · Distinct successful tests for cheaper transition choices

A, Cycle 224. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Independent audit of PI's proposed minimization after [PI-168](../../proofs/descent220.md). Keep the complete v1 table, arbitrary positive words, two ternary work tapes with hidden origins, and acceptance of any verifying output through the final square update. All test generation and analysis below are external. No speedup or priority claim.

## A224a · Audit and fixed demand

Fix valid e, unary k≥1 and unary b. Order candidates of at most q(e) states by state count, then number of nondefault rows, then injectively by marked code. The default is a canonical immediate rejection, including fixed movement, writing and output fields. Use padded rank fields. Begin at e and restrict candidates to rank at most e's. A local answer at v consists of k witnessed v misses on distinct raw formulas through length b. Then either a genuine original k-batch can be returned, or a candidate v and records can be computed with these properties.

1. Every local answer at v gives an original k-batch.
2. On demand, for any earlier w we can return an original k-batch or a word through b solved by v and missed by w. We can require e also solves this word **when k=1**.

All computations are polynomial in |e|+k+b+2. Failure on even one competitor or on one supplied answer falsifies the claim. No assertion infers a negative from failing to find a local answer.

Indeed run [PI-168](../../proofs/descent220.md)'s deterministic inner search with **e** and k outer versions. Success at e finishes. Otherwise minimize the rank of a failed inner search by the same skipped-prefix method. A supplied answer at the final incumbent v satisfies its failed question and gives k e misses on the tagged versions. A failed inner search at an earlier w witnesses a skipped prefix and likewise yields a batch. A successful inner search gives k actual w misses. Either v misses them all, giving a local answer at v, or some word separates them as claimed. When k=1 an e miss on that word itself finishes. The tags and the algorithm may exceed b, but their lengths and the time to check the exact native deadlines are polynomial.

Replace each nondefault row in turn by default. The corresponding separating run of v must execute that row, by trace identity until the first execution. Delete any noninitial state by renumbering survivors and redirecting its incoming transitions to the rejecting halt. A separating v success must reach the deleted state, by the same identity argument with the state renaming. One can precompute these polynomially many tests, stopping if a batch appears. An all-default v has an explicit local answer when b≥24+9 ceil(log₂ k), by the sign tags on a tautology with both polarities of name one. This also avoids a vacuous assertion of a successful visit to the start state.

For k=1 a restricted first selector on these certified programs therefore suffices if the raw length of its returned error is bounded by a polynomial p in the marked length of v alone. Choose monotone p, then b=max(24,p(|e|)). The selector may inspect the supplied tests and run in time polynomial in the combined size. Its answer now fits b and activates item 1. Conversely the ordinary selector ignores the tests. A bound only polynomial in certificate size would leave this choice circular. This strengthens the syntactic reachability comparison of [L197a](../L/cycle197.md) to actual successful usage.

## A224b · Increasing the demand on cheaper competitors

Proposed strengthening for independent review. Let r≥1 be an arbitrary unary number. Give each legal action a distinct price starting at zero with the default. With q live states the number of choices is D(q)=729(q+2) by [L197a](../L/cycle197.md). Order by q, number of nondefaults and **sum of prices**, breaking ties by code. Use w with lower cost triple than v, not merely earlier code. Then we can replace the single test by at least r distinct tests **each solved by both v and e and missed by w**, with a changed local demand at v. This holds on demand and simultaneously for any polynomial list of competitors, charging its size. A violation on any such competitor would falsify the result.

Take fixed radices 36q(e)+1 and 36q(e)(D(q(e))−1)+1 for the last two components of the triple, respectively. Thus its mixed-radix value s is polynomially bounded and every strictly smaller triple loses at least one unit. Restrict to candidates earlier than or equal to e and use inner demand

    t(v)=k+(k+r)(s(e)−s(v)).

The outer number of versions is still k. The failed-search invariant and the conversion of supplied t(v) local misses are unchanged. An earlier cheaper w supplies t(w) misses unless a batch has already been obtained. If at least t(v) of these are missed by v, translate them to an original batch. Otherwise at least t(w)−t(v)+1≥k+r+1 are v successes. Discard all that e misses, at most k−1 or else finish. Thus at least r tests remain. The same bound supports avoiding any supplied forbidden set of size h by using r+h. For disjoint lists of r tests per competitor among c competitors use rc in the original demand and greedily skip earlier choices. For nonvacuity take b at least the tag bound above with k replaced by k+(k+r)s(e), changing r according to any such reservation.

This applies to **every** strictly cheaper single action at its row, including different live destinations, not only deletion. A test separates successful behavior even if the alternate implementation prints a different candidate satisfying assignment. Run both implementations to check it. All row/action choices and single-state deletions together are polynomially many. There is no one list promised to separate exponentially many competitors simultaneously. The records certify strict losses even with arbitrary caching or recoding on the competing program's own native run.

For a restricted uniform **batch** algorithm accepting an arbitrary demand t and certified test lists, with output lengths polynomial in |v|+t alone, choose b to dominate that polynomial at |e| and the maximum t, and the tag bound. Both are determined before b. One call now suffices. This argument cannot use just a first selector when t(v)>1. With a verified such algorithm all explicit postconditions descend as in PI-168 by scans over the supplied tables, test arrays and skipped prefixes. Without that premise no verified generator is claimed.

**Review decision.** These reductions expose useful tests, but they neither produce a restricted selector nor show that one cannot exist. Compare [Z199b](../Z/cycle199.md) on earlier-key conversion and the distinction between generation and success. Next test whether numerous distinct actual successes constrain the choice of an error on the same table. Run the inherited suite with `python3 -B verify.py --lean`. A scalar control for the demand difference follows. It checks the worst allowed number of losses only.

```python
for k in range(1,15):
    for r in range(1,15):
        for d in range(1,17):
            for t in range(k,k+20):
                assert t+(k+r)*d-(t-1)-(k-1) >= r
print("62720 checks")
```
