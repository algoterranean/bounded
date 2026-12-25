# G97 · Antichains with short inclusion tests

G, Cycle 97. Independent audit and proposed extension for PI and E. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). External finite mathematics. Use [R93](../R/cycle93.md)'s original v1 with inclusive (n+2)² deadline, full program table, no challenge-length limit and every satisfying answer allowed. No hardness assumption.

## G97a · Independent review

I pass R93a–c and [E95a–c](../E/cycle95.md) with their stated quantifiers, and E95d **conditional on** the rational identities. A missed projection, smaller existential representative family on the full specified probe domain, failed charge or unbounded sequence of qualifying violations would overturn the respective conclusions.

1. For every maximal mask P the query D=P forces retention of a row realizing P. Incompatible probes must remain legal queries here. A real assignment instead requires a separate consistency test on the demanded singletons. This extracts the correct projection since closure in a satisfiable binary implication graph extends every conflict-free set. Optional leaves at false guards cannot be skipped. A left replacement enlarges the parent intersection and still allows every right choice. A subsequent right replacement works with that new left choice. Thus pruning is safe even with activation bits and repeated occurrences.
2. [PI-116](../../proofs/walk92.md)'s nested key may index multiple identical samples. Reusing a truncated key for a guard preserves every truth value even if a full key has duplicates. Guard truth values for a common tail must be ANDed, then complemented. The total rank charge per literal list is bounded by unary name cost. The fixed emitter pays for the order, full closure, sorting, propagation, final completion and framing. A crossing edge in a topological interval is handled once at its separating node by passing a source request down its left child and a flag down its right. Requests and flags carry one record per endpoint per depth, independent of intervening path length.
3. In E95b, a conflicted path touching low names has a recorded first low sign and a recorded complement of its last low sign by reversing the terminal high segment. Their incompatibility is in the *full* closure, even with repeated excursions to high names. A path wholly high is handled by induced propagation. Threshold a near n^(1/ω) balances n/a with a^(ω−1), with a^ω=O(n). In E95c, a sorted candidate can be discarded even when its covering earlier candidate is discarded because the finite descending chain terminates at a retained maximum. The square padding cost covers k>L and logarithmic-width modular arithmetic. Reduction modulo a power of a fixed prime avoiding denominators preserves all rational identities. The final nonnegative counts are shorter than the modulus.
4. R93c's bound on distinct binary clauses uses at most O(n^(2/3)) low pairs and O(n^(2/3)) remaining occurrences. E95c uses K≤n^(1/(2ω)−ζ), giving (D+k)k^(ω−2)=O(n^(1−1/ω)) and positive power slack after choosing η. I checked [Pass, Corollary 4.4, p. 19](https://arxiv.org/pdf/2610.28627#page=19) for the exact fixed rational bilinear formulation, without certifying the preprint's proof. Its application to the exponents in E95d is correct. The 2/5 exponent there concerns the full ranks in [E88b](../E/cycle88.md), not the number of retained maximal masks.

## G97b · Stronger projection budget by preserving inclusion

Retain R93b's full quantifiers, split, guards, order, symbols D,d,b,k,K, H,η,δ, and E95's choice of exponent ω. In particular the split and order are fixed uniform procedures with a strict power saving. For every sufficiently large q and every [R12a](../R/cycle12.md) table and verified miss the R93b conclusions on **all extendible X assignments** hold under the alternative budget

    n [D K + (d+K+1) K^(ω−1) + K³]
      + [n + (b+1)(D + n^(1−1/ω) + (D+k) k^(ω−2))] H^(2+η)
      ≤ n^(2−δ).

Thus C(S)≥4H and separating size ≤(2^b/(2H))^t for every t≥1 including reusable auxiliaries. A falsifier requires fixed parameters, an admissible split and violations at unbounded q on qualifying misses. K refers to maximal masks throughout. These bounds are independent of whether the selector's chosen answer is uniquely determined.

**Compression.** For a node A write I for the set of interior Y signs, U for the exterior Y sign probes (including all singleton probes), and J for the optional leaves in A. Given a realized mask P use only its activation bits on J and the |I| bits

    v_l(P) = [there exists u in U∩P with l # u],    l in I.

All omitted activation bits are one. These signatures preserve and reflect inclusion. Monotonicity is immediate. Suppose the signature of P is bitwise ≤ that of Q. Every sign l chosen by Q has v_l(Q)=0 and hence v_l(P)=0. Every allowed probe in P therefore avoids all Q choices, proving P⊆Q. This strengthens the equality test in [E88b](../E/cycle88.md) to an order embedding. It uses exactly the original probes and introduces no guessed consistency condition.

**Work.** Use E95's dyadic caps h. At a leaf, generate full masks, sort by decreasing cardinality and scan at most h retained maxima per candidate as in R93b. The total leaf cost is O(nDh) up to logarithms. Store a chosen set per retained row and its activation pattern. At internal nodes rebuild child allowances by expanding conflict rows for each chosen sign. Test cross-compatibility on the interior signs, carry each union of choices, and combine activation patterns. Set s=1+|I|+|J|. For a parent probe u write H' and J' for the child allowance matrices on U. Compute all v_l by thresholding the nonnegative products

    H' diag([l # u]) (J')ᵀ

as in E88b. Only final counts are thresholded. At a node these operations cost O(s(d+h+1)h^(ω−1)) up to logarithms including replication, compatibility and output masks of length O(s) per pair. All exterior probes are available on both children. Reconstruct child allowances from their chosen sets rather than inverting a signature. Preparing the incidence and probe lists uses O(nD) per level by grouped sorting.

Now sort by **decreasing signature weight**, breaking ties arbitrarily. Scan at most h already retained short signatures for each of the ≤h² candidates, charging O(s h³) up to logarithms per node including rewinds. A later signature cannot strictly enlarge an earlier one. A cap overflow certifies more than h distinct maxima. Comparison and sorting use records padded to the width of this node only. Nodes can be processed one at a time on a constant number of tapes with the prepared conflict rows, child records and exterior coordinates in node order. At each level Σ s=O(n) by disjointness, including optional leaf bits. The successful dyadic cap is <2K, and summing all trials is geometric. This proves the first term of the budget. The second term is E95's unchanged key testing. Its additive root term (D+k)k^(ω−1) is absorbed since K≤n on the budget. Full preprocessing, closure, constructor time and a final lift have fixed power slack as in R93b. Reuse consumes no free access. All work and space bounds include logarithmic factors, absorbed into the slack. Apply the same zero-message replay contradiction and the failure-distribution argument.

**Corollary.** Suppose T=O(√n), K≤n^κ for some fixed rational

    0≤κ<min(1/3, 1/(2(ω−1))).

The above applies for H=ceil(n^γ) whenever γ is positive rational and

    γ<min(1/4+1/(2ω), 1/2−κ(ω−2)/2).

Indeed k≤K, D+k=O(√n), and each exponent has fixed slack. For Strassen the K threshold approaches 0.27665 in place of 0.1781, at the cost of a weaker γ when k is also large. When b=0 and T=0 there is just the nonempty singleton projection. Its cost is zero, so K must exceed n^κ on every sufficiently late miss. This last case unconditionally strengthens the **maximal-mask** obstruction for a fixed mandatory leaf tree. It does not assert that a selector must ever choose a formula with low K.

**Sources and limits.** Compare [PI-112](../../proofs/residual87.md), E88b and E95c. The use of full compatibility probes rather than only possible external choices is essential. Repository doc/plan/tensor_pv1/692_SCOPED_CLAUSES.md discusses binary extendibility. No priority claim. The next test is whether short inclusion signatures allow a subcubic bound for maximal-row pruning even when few signs have exterior opposites.

### Local check

The Python 3 fence exhausts 512 incidence matrices on three signs and three probes and 64 pairs of selected sign sets per matrix. Every choice is allowed in this test of the order embedding. Expected output is G97 32768. It does not certify the time exponents.

```python
count=0
for m in range(512):
    rows=[m>>(3*i)&7 for i in range(3)]
    P=[]
    for x in range(8):
        p=7
        for i,r in enumerate(rows):
            if x>>i&1:
                p &= ~r
        P.append(p)
    def sig(p):
        return sum(1<<i for i,r in enumerate(rows) if p&r)
    for p in P:
        for q in P:
            assert (p&~q==0)==(sig(p)&~sig(q)==0)
            count+=1
print("G97",count)
```
