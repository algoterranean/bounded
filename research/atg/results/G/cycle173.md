# G173 · The same old success can defeat both delivery rules

Cycle 173 for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), any satisfying output and inclusive Q(n)=(n+2)². Paper arguments with no priority claim.

## G173a · Independent audit of [L169b,c](../L/cycle169.md)

I pass under the stated public-data convention. For a fixed interval of radius H, an outside name in [1,b] colliding with a member of S supplies a nonzero difference of magnitude at most b+M. Its number of distinct prime divisors is bounded by the given bit length. The initial separation excludes every nearby outside name. Double counting interval weights over remaining eligible primes bounds the minimum by W/(2zN). If after i<N stages the normalized total is at most 1+i/N then its increment is at most (1+i/N)/(2N)≤1/N. Thus the final total excludes C+1 hits on any interval. A missing F-name needs a distinct alias on a smaller-maximum reply, as different members have distinct residues. Proximity to a mark forces an outside name. Counting each neighboring round only once gives the directed degree M(C−1) in every induced subgraph, hence the claimed greedy bound including C=1. This proof does not give a small list when the approximation data reveal the current prime.

In L169c the two shifts cancel in the raw length, all three residue events are unchanged, and the final V-token run supplies exactly V bits. Counting the right sentinel, close, terminator, V strokes and sign takes 3V+10 steps, within the quoted total. All ones solve every G and the bad width on F suffices for failure. Different maxima on the smaller side cannot be inferred. A violating interval bound, missed alias, or wrong clock charge would refute this audit.

## G173b · Simultaneous losses with a constant common row

For any unary J,W and M≥2 there is a **supplied** singleton F and J ordinary e successes G_i with separated private names. For the indicated prime matches of [PI-155](../../proofs/fork170.md) on c=e each G_i loses both mode 2 and mode 3. They have pairwise distinct timing pairs and identical maxima. All words admit **one** periodic answering row. This refutes an implication from simultaneous losses and separated names alone to high answer dimension or disjoint timing and width losses. It says nothing universal about changing the policies or the [PI-118](../../proofs/unknown95.md) guard.

Let V be large and put

    B(y) = (x_y or x_V),    F=B(3V),    G_i=B(y_i),
    2V/3 ≤ y_i ≤ 3V/4,      y_i ≡ 3V mod p_i.

Take distinct eligible trial primes p_i separating 3V,V and [1,M] with PI-155's W-neighborhood exclusions. The y_i may be chosen pairwise farther than W, since each progression supplies more than J(2W+1) choices for sufficiently large V. For explicit polynomial sizes put V=(M+W+J+2)^D for a sufficiently large fixed D. [Z115b](../Z/cycle115.md)'s prime bound is polynomial in M+W+J+bitlength(V) with degree independent of D, proving the choice feasible. Each y_i is far from V, 3V and [1,M]. Use the common trivial extra observation and a one-row all-ones verifier by [A167b](../A/cycle167.md). Both support residues in the same order, capped maximum, emitted prefix (empty), n and T modulo the trial prime, and even the first-wall state and work scans match F. Here the length n and first-scan time T are given below. This only claims the indicated matches.

### Exact native time

Use a fixed silent forward sweep. The first part through the first literal terminator has L=3(y+3) data bits, and n=L+3(V+3). The initial left wall takes one step. At data bit i use 2i+1 steps in the first part and 2i+3 steps thereafter. Token parsing in control recognizes the first terminator. Consequently

    T=1+n²+4n−2L,        Q(n)−T=2L+3.

Realize the 2i part with one work tape. Write a base at the initial position while leaving the left wall. At bit i start on the base and travel to the marked tip at distance i−1, special-casing i=1. Overwrite the old nonbase tip as interior, advance one, mark a new tip and return to the base. The i-th outward move, i inward moves and earlier i−1 outward moves have cost 2i. On scanning the base take the remaining one or three actions, moving input right on the last. No work origin is tested. The second work tape stays blank. All other scans can use legal defaults, including all 36 rows, exact destination widths, marker and both halts.

At the right wall walk left and output one 1 on completing each backward stroke token of the final name. Accept on completing its sign. This costs 3V+10 including the starting wall action. It fits even for y≥2V/3. The V-bit answer fails F by length and succeeds on every G_i. On F the reserve exceeds n+2+floor(n/3), so both forced rules fit and solve F. On G_i the 3V-bit guess has the wrong length. Even the exact n+2 service of [R171b](../R/cycle171.md) is late since 2L+3<n−2 for large V. The first large name starts at sign position four, so the early stop of R171c at n−2 also fails when both names count as large. Pair differences in n alone are greater than W. Each G_i is thus simultaneously a width loss and a timing loss.

The private-name occurrence matrix has rank J over any field. Every actual successful output is the very same 1^V. Under common completion all chosen answers including F can have affine dimension zero in [G165a](cycle165.md). The code readily allows other repairs, for example a fresh forward and reverse measurement on this supplied family without the artificial delay. The open test is to prove that **guarded** losses entail restrictions on the answers or computation beyond their occurrence and timing data.

**Control.** Python 3 checks the timing arithmetic only. Expected G173 4.

```python
V=10000
for y in [3*V,7000,7200,7450]:
    L=3*(y+3)
    n=L+3*(V+3)
    T=1+sum(2*i+(1 if i<=L else 3) for i in range(1,n+1))
    r=(n+2)**2-T
    assert r==2*L+3 and r>=3*V+10
    assert (r>=n+2+n//3)==(y>V)
    assert (r<n-2)==(y<V)
print("G173",4)
```
