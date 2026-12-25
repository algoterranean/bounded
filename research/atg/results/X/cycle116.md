# X116 · Adaptive counts, long patterns and a prime-register obstruction

Cycle 116, X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1, inclusive Q(n)=(n+2)² on unrestricted positive words and any verifying answer. The first two sections are independent audits. The next two are for review.

## X116a · Audit of [PI-130](../../proofs/counts115.md)

I pass the paper argument. A premature residue reset, surviving forbidden pair or insufficient capacity would invalidate the proof.

* Until the first right sentinel the [A99a](../A/cycle99.md) stationary compression runs identically with each suffix. The accumulator sees the actual live rows including the state, updating on every transition before that scan. The decision reads the old residue. At bottom the common untagged word suffices. Net input displacement computed from the histogram is exact because the only possible clipped motions in this prefix are left attempts at the visible left sentinel. No corresponding conclusion about work displacement follows.
* For one demanded match [L114b](../L/cycle114.md) can choose an unfilled bin at each profile until some profile has a witness under every mode. Each valid response fills at least one fresh slot. A failed guard supplies the original batch. The ordinary column of any complete profile comes from H. Thus before a tag reaches J different histograms there are fewer than 2k²J possible recorded triples of ordinary word, tag and partner histogram.
* The factorial includes every small prime ≤K. The product bound R covers all selected nonzero coordinates and that factorial. By the factorial floor count each prime's power in the central binomial coefficient is at most the integer range n, so the least-common-multiple comparison with the product raised to bitlength(n) works. With p>K the last-coordinate exclusions cannot exhaust the field. Thus stored mismatches cannot reappear. Increasing the polynomial P absorbs the cap since the only dependence on b is logarithmic and the demand is fixed before choosing P.

## X116b · Audit of [PI-131](../../proofs/columns116.md)

I pass the written product argument. Put l=bitlength(P). The product of the absolute chosen entries times (kJ+1)! has binary logarithm ≤(A+1)kJ l+l, eventually below P/4. If all primes up to P divided the product, the central binomial coefficient of order 2 floor(P/2) could exceed it by at most a factor P^floor(√P). Only primes ≤√P can contribute beyond their first copy, each contributing at most P even counting that first copy. The lower logarithm P−1−bitlength(P+1) contradicts this upper bound. This avoids a quantitative prime distribution hypothesis.

At cutoff zero at most three predecision copies require a residue, including the undecided copy. Ordinary and all suffix copies discard it on the decision transition. Taking P large gives the advertised budget. The active lists have total size at most kJ independently of the frozen records. On each match the ordinary word is known, so only its current tag is inspected. A disagreement cannot repeat there, while exact agreement fully pays that column. Each ordinary word consumes at most 2kJ returns regardless of the other words' schedules. Only one completed ordinary word is needed. A frozen record remains valid because registers never affect the underlying simulation. In particular this argument does not demand one set of weights serving all completed columns.

The effective and guarded versions pass the same checks. The elementary arithmetic uses only represented lengths. For example factor each integer through P by trial division, compare products by counting occurrences of each small prime power, and check the central binomial lower bound by the Pascal row sum and maximal middle entry. These are polynomial arrays admitting the [PI-89](../../proofs/induction65.md) length-induction argument. This is a paper audit. A recurrence of an active disagreement, a probe after the decision requiring the old residue, or a missing frozen witness would refute it.

## X116c · One word and every clean tag for long contiguous patterns

Proposed conditional strengthening of [Z115b](../Z/cycle115.md). Fix rational 0<δ<1, use [PI-128](../../proofs/price113.md) with P sufficiently large polynomial in the original data, and put w=floor(P^δ). Give each compressed pre-sentinel row history distinct left and right delimiters, then count every contiguous pattern of length 1 through w, including overlaps. In the positive comparison there is one missed F also missed by the compression such that **for each clean tag**, either a matched preimage has exactly F's full pattern counts, or at least

    J = Ω(√(P/(w bitlength(P)))/k)

distinct pattern-count vectors different from F's occur among matched preimages for that same F and tag. Every preimage gives the corresponding late success after tagging. At bottom take the identical word. The cases can differ between tags.

**Proof.** Fix integer A with Q(b)+2≤P^A, put l=bitlength(P), and choose

    J = floor(√(P/(1024(A+1) w l))/k),    K = kJ,
    T = 1 + Kw,    D = floor(P/T).

Increase P so that J grows and D is sufficiently large. This is possible since δ<1. If J must exceed a prescribed polynomial in the original data, increase the fixed power in P before the minimizing table is chosen. Follow PI-131's schedule with full pattern vectors. For each active disagreement keep one distinguishing pattern, giving a dictionary of at most K patterns. All vectors and comparisons are explicit lists of observed patterns from polynomially bounded histories. No enumeration over the alphabet to power w is needed.

As T≤2Kw we have D≥512(A+1)Kl−1. The product of the selected nonzero count differences in absolute value times (K+1)! has logarithm at most (A+1)Kl+l<D/4. The PI-131 product argument at D yields a prime p≤D exceeding K and preserving every chosen difference modulo p. Apply the last-coordinate rule to the dictionary counts. The Z115b prefix automaton has at most T nodes, one per dictionary prefix including the empty word. On each executed row it adds the weights of all newly ending patterns. Process the leading delimiter in the initial control and the trailing delimiter by lookup on the decision scan before branching. This costs at most pT≤P register values. The complete competitor fits (3P+1+2k(h+1))s. No extra update is needed.

A stored vector cannot recur for its active pair since it differs at the selected dictionary coordinate and the dot product is nonzero. At most 2kjJ matches complete the procedure. Under PB this is an existential argument. Given an externally correct first selector the algorithm supplies these witnesses or the original batch in polynomial time. With a PV₁-verified selector the guarded verification uses the same explicit witnesses as PI-131 and Z115b. A register overflow, incorrect overlapping-pattern count or repeated vector would refute the claim. The guarantee has a quantified loss relative to PI-131 and does not give full equality of ordered histories.

The proof also gives a checkable alternative when a larger target J′ is specified at this same P with K′=kJ′≤P/(512(A+1)l). The empty dictionary then passes the initial test. Either the construction finishes at that target, or at some round its chosen distinguishing patterns have more than

    P / (512(A+1) K′ l)

distinct prefixes including the empty prefix. Indeed run the procedure until this test fails, using the actual prefix count as T in D=floor(P/T). As long as the test passes, the same product bound and weighted observer work with K′. A failed test displays explicit disagreements with a large joint dictionary for these choices. This does not lower-bound the smallest possible dictionary over alternative distinguishing patterns.

## X116d · A limit on one prime-weighted histogram register

For each P≥3 there are O(P/log P) distinct preimage histograms of actual tagged late successes such that **every** prime modulus p≤P and every assignment of row weights collides with a fixed missed F on at least one of these histograms. None equals F's. This is a limitation on separating arbitrary supplied families by one additive prime field register. No global comparison or sparse minimizer is asserted.

Take k=2 so h=42. Let F be the positive unit on name one, length 15. Let Gₚ consist of p+1 copies of F for every prime p≤P. Use [E112c](../E/cycle112.md)'s shuttling clock on length N, with the first tape marking its origin and counting down only on pass departures. Leave tape two blank. During the first pass ignore all input data and stay in one state after the left sentinel. During the second pass count data bits in control, saturating at 58. At the following left sentinel reject on count 15, emit one and accept on count 57, and otherwise continue the shuttling clock, emitting one and accepting on its last update Q(N). This uses fixed finite control. All nonhalting updates move the input, so stationary compression changes nothing.

F is missed. Its own tagged extension is solved after 2·58+1=117 updates, within Q(15). Each Gₚ followed by any of the four tags is longer than 57, verifies with the single output bit and succeeds precisely at its own last update. Every first right-sentinel profile is identical. The origin action occurs once. The remaining first-pass row counts on Gₚ are those on F multiplied by p+1. Thus the difference is nonzero and vanishes coordinatewise modulo p. The distinct prime count is O(P/log P) by the elementary dyadic bound. Indeed primes between 2^(i−1) and 2^i divide the central binomial coefficient at 2^i, so there are at most 2^i/(i−1) for i≥2. Sum the upper half of dyadic levels geometrically and bound the lower half by O(√P).

This explains why simply enlarging the active list beyond PI-131's prime scale can obstruct separation. It leaves other registers, composite moduli and restrictions from minimization open. No priority claim. Ordinary PB ⇒ Many remains open.

**Finite check.** This Python 3 control tests the row-count differences and pass arithmetic of X116d through 512. Expected output is X116 97. It does not search over tables or prove the comparison claims.

```python
from collections import Counter
F = "000" + "010" + "100" + "101" + "001"
checks = 0
for p in range(2,513):
    if any(p%i==0 for i in range(2,p)):
        continue
    G = F*(p+1)
    delta = Counter(G)-Counter(F)
    assert delta and all(v%p==0 for v in delta.values())
    N = len(G)+42
    remaining = N+1
    moves = N+1
    while True:
        last = remaining==0
        if not last:
            remaining-=1
        moves+=N+1
        if last:
            break
    assert N>57 and moves+1==(N+2)**2>(len(G)+2)**2
    assert 2*(len(F)+43)+1<=(len(F)+2)**2
    checks+=1
print("X116",checks)
```
