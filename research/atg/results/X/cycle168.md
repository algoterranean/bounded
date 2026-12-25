# X168 · Audit of the probe and affine bounds, and the size of the unseen suffix

Cycles 166–168, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive Q(n)=(n+2)², any verifying answer. Paper arguments with no separation or priority assumptions.

## X168a · [R163a–c](../R/cycle163.md) pass

I reconstructed the claims with u(j) counting completed transitions before the first *live* scan of j+1. A missed renewal deadline, incorrect work scan, need for an unknown input symbol or unsound substitution would refute the audit.

* The shorter completions use only the old names unless extending the empty formula. An early acceptance before the shared boundary might happen to verify. A new tautology with one of two larger maxima evades its exact output length, giving k distinct failures after adding labels. The common halt may fall after the cutoff on some extensions. Those executions already missed. The shorter timing-miss descent uses a strictly decreasing length and the [PI-118](../../proofs/unknown95.md) guard at every new word.
* At an authorization p₀ let a=x−p₀<D. The maximal outbound displacement is D−a. If not cut short by a new launch or wall, x progresses to p₀+D in that many moves. A deferred nearer goal during an old outbound trip is reached at least as soon. The gap is at most a+2(D−a)≤2D. At H steps of a surviving plan the hypothetical moving-back head is at most max(0,p₀+2D−a−H). The logical head is at least max(0,p₀+2D−H). They meet earlier or now, since a crossing from gap one is replaced by a stay. At a physical wall the plan can only return sooner. The scan tree overapproximates the actual path, including every hidden work stall, since it grants all scan triples.
* Until meeting or renewal, leftward logical access at step i≤H goes at most i places left of p₀. The cache at launch suffices. Shifting the cache cannot lose a still-needed site before H, since visiting a point more than H away and then returning would take more than H steps from launch. During the rightward approach every missing new cell is physically seen before or on demand. Renew only with the fresh cache test. If p is a first logical visit, its preceding H cells are present from their last approaches. An earlier physical sentinel scan sees a possibly shorter emitted prefix. The [R120a](../R/cycle120.md) observer tests that actual prefix. An old success still owes at least the corresponding suffix length or one halt, whichever is larger. No renewal adds a row or changes the two work actions.

## X168b · [G165a–c](../G/cycle165.md) pass

The bound is on a concrete implementation for fixed output rows. The counterexample charges a controller required to be sound on **all positives**. A larger mask family than counted, an omitted key test or a sound collision at two key cuts would refute this review.

* The flat count uses at most four times the main term for the Gaussian coefficient, consistent with [Kötter and Kschischang, Lemma 4, p. 13](https://arxiv.org/pdf/cs/0703061#page=13). Endpoint codimensions have coefficient one. A translate costs 2^j choices, giving j(d+1−j). Intersect the exact trace on the sample with the exceptional-name mask, then specify the exceptional-row bits. Redundant constraints have no further cost. This differs from taking the affine closure of feasible assignments in the parent repository's `doc/s12_affine_propagation_learning.md` §1. R120a supplies survivor and output-compatibility control with no extra traversal.
* Thinning a cover preserves its dimension upper bound after intersection of the proposed row deletion with the thinner list. Products of the thin and poor-word observers fit the smaller budget in [D161b](../D/cycle161.md) before the prefix-selection budget. The universal deletion claim refers to the resulting K and varying covers, without requiring a budget independent of c.
* In the crossed input choose x from the affine test basis and z=A(x)≠B(x)=w. The merged clause fails under its normal answer. The escape answer with key B satisfies every full remaining clause and the merged one because A differs from B. No full clause B remains. Rows recover x,z,w by projections and XOR. The unequal pairs span their full affine space for t≥2. The indistinguishable forward sweeps thus give the asserted collision lower bound. This does not establish an obstruction to a different computation.

## X168c · A shorter and asymptotically optimal probe radius for prefix counting

For every valid e, unary k and witnessed positive F of length n, put a_t equal to the number of legal t-token formulas satisfied by one fixed infinite assignment. This count is independent of that assignment. Write T(k) for the least integer t≥0 with Σ_{i≤t} a_i≥k and D=19+3T(k). If n≥D, then either k distinct e misses occur within polynomial length in n+k, or

    u(n−D)<Q(n−3).

For a shortest actual timing miss the same bound holds with D=19 for every k, subject to the same batch alternative. A violation without the batch refutes the claim. The bound replaces the radius in R163c without changing its launch condition or width requirements.

**Close a raw cut.** The cut after j=n−D bits retains two bits of a token. For 01 complete the sign true on name one, add a stroke, terminator and close, spending ten bits. For 00 finish the actual delimiter and add a true name-one literal and close if opening, spending at most thirteen bits. For 10 finish the actual token, add the terminator if this was a stroke, then add a true name-one literal and close, spending at most sixteen bits. All earlier completed clauses hold. Under the witness extended by zeros append k distinct true formulas of at most T(k) tokens each. Each completion has length at most j+16+3T(k)=n−3. These appendices need preserve only this witness. If u(j) is late all fail by timeout, or R163a's early-halt argument applies. For the shortest timing miss use the empty appendix and invoke R163b's descent. In this case the maximum does not increase.

**Count.** In a formal variable x define L=x³/(1−x). This counts one choice of sign per name. A satisfied clause counts an arbitrary sequence of signed literals less an all-false sequence, plus its delimiters. Hence

    C(x) = x² ((1−2L)⁻¹−(1−L)⁻¹),     Σ a_t x^t = (1−C(x))⁻¹.

Let r be the unique positive solution of C(r)=1 before the first pole (r≈0.559305). For c_i the clause counts, p_i=c_i r^i is a probability distribution with exponentially decreasing tail, by convergence at a larger argument. Then b_t=a_t r^t satisfies b₀=1, b_t=Σ_{1≤i≤t} p_i b_{t−i} for t≥1, so b_t≤1. Every b_t for t≥5 is positive by a single unit. Starting with the minimum for 5≤t≤9, each new minimum for t≥10 loses at worst the factor Σ_{i≤t−5} p_i. Their product is positive since the omitted tails are summable. Thus a_t=Θ(r^(−t)) and

    D = (3/log₂(1/r)) log₂ k + O(1),     leading coefficient ≈3.579.

Enumeration of all raw appendices through 3T(k) bits and checks on the supplied assignment take polynomial time in k+n. The exact cutoff uses the integer recurrence, with no real-number oracle. The R163c table budget remains polynomial including the 36 rows, shifted halts and widths, before fixing the PB horizon. As in [PI-134](../../proofs/passive120.md), the probe still needs authorized motion and a usable offer. This witness-dependent count cannot replace the globally valid tautology tags in D101.

## X168d · Counterexamples to improving the cut by local counting alone

* At distance 18 force x₁,x₂,x₃ false by preceding units and end with (+x₁ OR −x₁). The prefix stops after the final clause's positive sign. A strictly shorter completion has at most 15 bits left, hence one positive literal of index at most three and no room for another literal. No positive shorter completion exists.
* For k≥3 put t=T(k−1)≥5. Fix all first t names by a unit header P, j=|P|. Append a single true unit of t tokens (index t−4), giving n=j+3t. Exactly Σ_{i<t} a_i<k−1 shorter positive words extend P, since their appendices cannot reach any free name.

In either example a native table can delay until Q(n−3) completed steps before scanning j+1 on this prefix, where j=n−18 in the first example. Use a full trie through any prescribed finite horizon B≥n, storing answers off-line. Recognize the prefix on its last bit, wait there, and move right on the last delay row. Every shorter matching positive times out. Reject the designated word after scanning it. Every other matching positive of length N≥n through B still costs at most Q(n−3)+N−j+1+N≤Q(N) including output. Unmatched positives take at most 2N+2 steps. Both work heads can stay, with no emissions before a decision. Thus the first example has only one error and the second fewer than k through B. This rules out radius 18 for the strict shortest frontier estimate, and any uniformly smaller leading logarithmic coefficient for the all-word estimate, since u is nondecreasing. The table has exponential size in B including all row fields. There is no separation at a horizon polynomial in its own marked length.

**Control.** Python 3 verifies the integer recurrence through 16 tokens by independent clause enumeration. Expected X168 418 940.

```python
N=16
a=[1]+[0]*N
def clauses(r,yes):
    if yes: yield r
    for t in range(3,r+1):
        yield from clauses(r-t,yes)
        yield from clauses(r-t,True)
def count(n):
    if n==0:return 1
    return sum(count(k) for k in clauses(n-2,False))
lits=[[1]+[0]*N for _ in range(2)]
for n in range(1,N+1):
    for s,u in enumerate(lits,1):
        u[n]=s*sum(u[:max(0,n-2)])
    a[n]=sum((lits[1][m-2]-lits[0][m-2])*a[n-m] for m in range(5,n+1))
    assert count(n)==a[n]
print('X168',a[N],sum(a))
```
