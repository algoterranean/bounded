# L183 · One public menu for all short affine certificates

Cycle 183, L for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1](../Z/cycle32.md), inclusive square and any verifying answer. T denotes universal PV₁. Paper results, no priority or separation assertion.

## L183a · A uniform family, including its T proof

Fix a positive standard integer a. For unary u≥2, M≥1 and binary b≥1 put t=a·bitlength(u), h=bitlength(b+2), P=32(M²h+3)². An FP function of these inputs lists polynomially many periodic Boolean rows of periods ≤P and polynomial total description length in u+M+h. For **every** consistent binary system of ≤t affine equations using ≤M different coordinates in [1,b], some listed row satisfies the system. One T-provable open implication takes any such supplied system and a solution on its displayed coordinates to an index in that same list. A single omitted system, a nonuniform choice or polynomial dependence on b in the table cost would refute the claim.

Include every prime p≤P. By [Z115b](../Z/cycle115.md) one separates all displayed coordinates. Indeed at most M²h prime factors of nonzero differences have to be avoided, counting repetitions. For each p use the same binary field of order Q, starting at two and squaring the order until Q>P·2^t. Thus Q≤(P·2^t)². For every x,y in the field include the row

    i ↦ dot(y, x^(i mod p)) over the binary coordinate vectors, with x⁰=1.

There are at most P·Q² rows in total. Reduce the given equations at the separating prime and retain a maximal independent subsystem of r≤t rows. The supplied solution ensures the dependent equations follow. Each nonempty combination of these rows is a nonzero polynomial of degree <p when its residue coefficients are taken as coefficients in the field. At most (2^r−1)(p−1)<Q values of x annul any combination. At another x the r evaluation vectors are binary independent. Choose y by elimination to impose the r right sides. This includes r=0. In fact at each prime separately the menu hits **every** consistent system of ≤t equations on the p residue positions, without a support bound.

This is the [Alon, Goldreich, Håstad and Peralta powering construction, §5 Construction 3](https://johanhastad.se/almostindep.pdf#page=10), used also in [G32](../G/cycle32.md), [A69](../A/cycle69.md) and the parent repository's `doc/plan/tensor_pv1/572_PARTIAL_COLLECTION.md`. Here we first separate sparse **physical indices** and charge a separate real trip per trial. For the proof in T use the explicit tables from the parent `doc/plan/tensor_pv1/421_BINARY_BATCH.md` §5. Start with α=1 outside the image of z²+z. Adjoin w with w²=w+α. The norm of f+gw is f²+fg+αg², nonzero on a nonzero pair by the no-solution condition. Expansion verifies the field laws and the norm gives inversion. The w coefficient of (f+gw)²+(f+gw) is g²+g, so αw is the next excluded value. Every stage checks the tables by polynomial scans. For each polynomial enumerate its roots, successively dividing off linear factors by synthetic division, retaining nonzero leading coefficient and all as yet undivided distinct roots. Count marks by scanning a Q-bit array. The at most 2^t subsets, bit matrices with elementary row operations and all prime-search products of Z115b are polynomial arrays. Check the successive invariants by length induction in S¹₂(PV) with explicit polynomial padding. The universal computation implications, including finding an index by search, descend by [PI-89](../../proofs/induction65.md). No counting axiom for unenumerated subsets is needed.

## L183b · A restriction on each actual loss

An affine implicant of a positive G is a consistent binary affine system on its v output bits all of whose solutions verify G. Rank counts independent constraints. For each non-tautological clause, the equations together with falsity of all its literals must be inconsistent. Elimination checks this in polynomial time on the explicit input. Equivalently a combination of the equations supported on the clause's names disagrees with the falsifying setting there. This follows by retaining the coefficients deriving 0=1 in elimination, and it supplies a local proof of satisfaction. T checks these same open witnesses.

Include L183a's entire fixed menu as extra trials of [PI-158](../../proofs/passes176.md) under [R178a](../R/cycle178.md), restricted to triggers with known prior length ≤M (increase the emission cap separately if desired). Increase r, Δ, D, H and the short cutoff **before** constructing B or the scout. If b=u^C, including M in u, all sizes depend polynomially on u and bitlength(b+2), with degrees independent of C. Choose C large enough for PB on this enlarged cap. For an effective conversion use the known bound of a supplied FP selector instead. Retain the original fixed bank for [G179b](../G/cycle179.md)'s descriptor tests. Hard keys and bad trials must be defined with this larger compiler from the beginning. The additional bank is identical for every policy.

Each slot uses its own modulus. Suspend the pending wall row and preserve both work tapes by stationary identity rewrites, with no emissions. Visit the left wall and parse on the return, charging 2(n+1) updates. Retain the first verifying row index and complete all slots. On success start [R171b](../R/cycle171.md) on the return scan and spend n+2 updates including acceptance. On empty return to the suspended row. Slots cost a sum of polynomial description lengths, with a polynomial index register, timers, prefix match (on a stable key with fixed emitted prefix), both shifted halts and 36 rows per state with full marked widths. The match uses a trie of the listed emitted strings, with the compatible slots precomputed per key. No product of all moduli or free processing step is required.

**Conditional conclusion.** On the protected branch without a batch, every actual old success G lost at such an active service has **no** affine implicant of rank ≤t using ≤M distinct names, regardless of knowledge of the current public policy. In particular no ≤min(t,M) consistent signed names hit every clause. Indeed all solutions agree with the pre-wall emission, since a disagreement supplies the opposing-unit batch of [A167b](../A/cycle167.md). A satisfying menu row would therefore deliver on time by R178a. A supplied small implicant on a lost success falsifies the conclusion or activates a batch guard. The local menu and guard computations have T proofs on explicit transcripts as in [Z170d](../Z/cycle170.md). This does not assert internal existence of a protected scout, a hard key, a selector or a negative SAT answer.

Even on an arbitrarily dense G, **any** rank ≤t implicant must have a non-tautological clause for which *every* local combination above uses more than floor(M/t) names. Otherwise choose one short combination per clause. A basis of the chosen equations has ≤t members and involves ≤M names. Its solutions still satisfy every clause and it is consistent by the given implicant, contradicting the loss. Thus a small-rank implicant on such a loss entails actual large clause width, irrespective of the number of repetitions.

[L169b](cycle169.md) and [X159b](../X/cycle159.md) allow replies to reveal the policy. Here the restriction holds even for a reply chosen after reading the whole marked table. It holds also with external correctness, so it gives no separation from verified correctness. A direction to test is whether verified generation forces a short local parity certificate on even one actual loss. These partners remain successes and PB ⇒ Many is open.

**Control.** Python 3 tests every pair of independent binary equations on six columns over the 16-element field. Here 3·5<16. Expected L183 1953 43.

```python
from itertools import combinations, product
def mul(x,y):
    z=0
    while y:
        if y&1: z^=x
        y>>=1
        x<<=1
        if x&16: x^=19
    return z
rows=set()
for x in range(16):
    v=[1]
    for _ in range(5): v.append(mul(x,v[-1]))
    for y in range(16):
        rows.add(sum(((z&y).bit_count()%2)<<i for i,z in enumerate(v)))
count=0
for a,b in combinations(range(1,64),2):
    sig={((a&r).bit_count()%2,(b&r).bit_count()%2) for r in rows}
    assert sig==set(product(range(2),repeat=2))
    count+=1
print('L183',count,len(rows))
```
