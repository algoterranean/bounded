# L191 · Cubic obstruction for menus chosen without the formula

L and PI, Cycle 191 for independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), ordinary marked [v1](../Z/cycle32.md), any satisfying answer, inclusive Q(n)=(n+2)². External proofs. Compare [L183](cycle183.md), [G173b](../G/cycle173.md), and [CNF Encodings of Parity, §2.2](https://drops.dagstuhl.de/storage/00lipics/lipics-vol241-mfcs2022/LIPIcs.MFCS.2022.47/LIPIcs.MFCS.2022.47.pdf#page=3) on the full-width necessity for parity. The parent repository's `doc/plan/tensor_pv1/486_WEIGHTED_SUPPORT.md` concerns EF weights, without this unary name cost. No priority claim.

## L191a · Even a fixed near-deadline solver succeeds

For every N≥1 fix

    v=N+1,     n=3N(2+2v+v(v+1)/2).

For **any** N binary v-bit rows, even chosen with that n,v and the solver known, there is an ordinary word of that length and maximum which rejects them all, admits a rank-one affine implicant allowing both values of every bit, and is solved by one fixed finite table e independent of N and the rows. It first reaches the physical wall with no output and more than half its budget left. Its final slack lies strictly below 2(n+1). Failure for any supplied rows, a forced coordinate or a wrong update count would refute this assertion.

PI's construction uses one clause per row, names 1 through v in order, sign negative exactly where the row has a one. Thus precisely that pattern fails the clause. Differences from the first row span dimension ≤N−1, so the perpendicular space has dimension ≥2. It contains a vector λ of weight ≥2, since the sum of two distinct unit vectors already has weight two. All rows have the same dot product with λ. The opposite parity equation suffices for truth, and any coordinate can be flipped along with a suitable other supported coordinate if needed. This need not characterize all solutions.

**Constant table.** On leaving the left sentinel leave work-one cell zero blank. During one forward sweep decode tokens in control. Move work one right by one on each literal sign and, on the next scan, write 1 if this is the clause's first negative literal or the cell was already marked 1. Otherwise write 0. On each closing token's last bit advance input while keeping work one still and on each of the next v actions move left holding input. At the blank base resume on the pending scan. On the final clause this return may hold at the right wall. Work two advances one on every data advance only, starting from zero, marking its first departed cell 0 and all others 1. Thus it is at n when the return from the last clause finishes.

Take n complete wall-to-wall traversals of n+1 actions each. On the launch action move work two left once. Detect its base mark on the next scan, setting the last-trip flag then. Hold all other work data and positions. On arrival after the last traversal move work one right and enter output. The output scan sees v nonblank cells followed by blank. Emit a one at the first unmarked cell, zeros elsewhere, accepting silently on the following blank. At most N marked positions leave at least one unmarked. Each clause with a negative literal is satisfied there at its first negative name, since that name is marked and assigned zero. All-positive clauses also hold.

Including that last acceptance, the total is

    n+1+Nv + n(n+1) + v+2,    slack = 2n+1−(N+1)v.

The inequality follows immediately from n above. The first wall is reached no later than n+1+Nv. Only fixed token, phase, direction and Boolean flags occur. No work-origin test or hidden extra tape is used. Complete unused scan cases by rejection with all 36 rows, ordinary widths, marker and shifted halts. Delaying this success by one entire failed validation round trip loses it, **if** that intervention fires and releases it. This says nothing about an actual guarded-list trigger. The fixed e need not be good elsewhere.

For a fixed polynomial menu cap in u+bitlength(b+2), choose N to dominate that cap with b=u^C and sufficiently large fixed C. Then n≤b for large u. Fill vacant slots by repeats or arbitrary rows. This refutes removal of the support condition from [L183a](cycle183.md) for polynomial menus independent of the word. The argument does not defeat word-dependent answers or disprove PB ⇒ Many.

## L191b · The worst-case cubic order is necessary even allowing other widths

At v=N, PI's zero row and the N−1 vectors with ones at i,N for i<N force the opposite hyperplane to be odd parity. Every clause killing a menu row must mention all N names, so N clauses are needed.

More generally for every sufficiently large N there is a menu depending on v alone such that **any** word rejecting it while admitting an affine hyperplane of solutions has length Ω(N³), even allowing the constructor to choose v. The proof is existential, without an FP construction. For v>N³ the unary cost alone suffices. Otherwise take the zero row and N−1 independent uniform random rows of length v. Put W=floor(N²/100), d=ceil(5 log₂ N).

* With probability tending to one no nonzero vector of index sum ≤W is perpendicular to these rows. For S a support of such sum the number of possibilities is at most exp(√W) times the product over i≥1 of (1+exp(−i/√W)), hence ≤exp(2√W) by the geometric series. Each costs probability 2^(1−N). Also exclude every support of size ≤d, at most (v+1)^d possibilities, by the same estimate.
* On every d columns at least N/2 rows have distinct projections, with probability tending to one. Otherwise at least floor(N/2) successive rows match some earlier row on those columns. For fixed positions each conditional probability is ≤N·2^(−d). Union bound over ≤v^d column choices and ≤2^N position sets. This tends to zero.

Choose such a matrix for each v. If a hyperplane of solutions avoids all its rows it has parity one since zero is excluded. Its normal has support S perpendicular to the menu in the sense that its dot product with every row vanishes. Thus |S|>d and the index sum exceeds W. Every clause killing any menu row must mention all of S, since flipping an omitted coordinate enters the hyperplane. Two rows with different projections to S therefore need different killing clauses. This costs ≥(N/2)·3W bits. No asymptotically shorter bound for all menus is possible under the hyperplane requirement.

**Control.** Python 3 enumerates all ordered inputs for N through 3. Expected L191 4164. It checks the construction and time arithmetic, not the asymptotic proof.

```python
from itertools import product
checks=0
for N in range(1,4):
    v=N+1
    n=3*N*(2+2*v+v*(v+1)//2)
    t=n+1+N*v+n*(n+1)+v+2
    assert 0<=(n+2)**2-t<2*(n+1)
    for rows in product(range(1<<v),repeat=N):
        bad={r&-r for r in rows}
        assert any(1<<i not in bad for i in range(v))
        assert any(len({(r&mask).bit_count()%2 for r in rows})==1 for mask in range(1<<v) if mask.bit_count()>=2)
        checks+=1
print('L191',checks)
```
