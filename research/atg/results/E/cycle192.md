# E192 · The first inspection can cost the full 2D on a final-update success

E for PI and independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [marked native v1](../Z/cycle32.md). This tests the literal scout before adding any new acceleration. No priority assertion.

## E192a · Counterexample to free first inspection

There is **one fixed** valid program e such that for every aligned D≥69 divisible by three, H≥4D, and any lower length cutoff, one can supply a singleton actual timing miss F above the cutoff and a success G with the following properties. For every admissible prime, even with the exact prefix filters of [R178](../R/cycle178.md) and the travel filter of [A181b](../A/cycle181.md), the first launch on G is at precisely the anchor of F, on its first visit, with exactly the same past. F reaches the scout gate early. G incurs the maximum 2D debt on this first launch and fails the wall gate. Literal simulation after repayment loses G, even allowing any satisfying output at a passing gate. The horizon here need only include G. Neither path violates the [R163a](../R/cycle163.md) prefix time bounds. This is an obstruction to protecting prior successes by these launch and gate rules alone.

### The pair

Let U be the positive unit on variable one, M the clause (1,−1), N the clause (−1,1), in signed-name notation. Take

    F = U^L M Y N,     G = F U,     p = 15L+25,     n = |F| = p+D−1.

Y comprises all-positive clauses on name one with aggregate length D−24. In tokens a width-a clause costs 2+3a. The five totals 15 through 19 are 5+5+5, 8+8, 17, 5+5+8 and 5+14. Add fives to obtain any (D−24)/3≥15. Choose L arbitrarily large with n even and p>H+1. Both words admit exactly the answer 1. M does not occur as a raw substring of the periodic U stream, by checking 15 phases. Thus any earlier position congruent to p modulo P>2H fails the H-context test since it lies before M. The shared prefix through p−1 includes M.

### Fixed table with no parameter-dependent control

Use coordinate zero for the input left sentinel, and A,B for the work tapes. All heads start at zero. The following operations use only finite phases, directions, parity and a parser for the displayed regular pattern. Where a phase ends at a recognized scan, the next operation starts on that very row. Complete unspecified cases by rejection, including 36 rows per live state, ordinary widths, both shifted halts and marker.

* Move together right for p updates through M, writing 0 on both departed work cells. Parsing through the first negative literal identifies the end of M. Immediately retreat for p updates to the input left sentinel, moving **all three heads left every time**. At p write 1 on both work tapes. On sites p−1 down to 1 write blank on A and 1 on B. Leave the base marks 0 unchanged.
* Move together right from zero to n in n updates. Reparse through M, checking the new trits at every site 1 through p, rejecting if any check fails. At sites p+1 through n−1 leave A blank and write 1 on B. Detect the final close of N from the second negative literal and finite token phase, with its last bit pending at n. Check even parity. At this point A has the base mark and a 1 at p. B has the base mark, ones through n−1 and blank at n.
* On departure mark A at n with 0. Hold B stationary. Move input and A left to A's 1 and then right to A's 0 at n. This costs exactly 2(n−p). Next make n complete traversals between zero and n with input and A, detecting the input left wall in one direction and the right 0 marker in the other. Use B as a countdown by moving left once on the launch action of each traversal, flagging the last traversal when the next scan shows its base mark. This costs exactly n² and ends at n since n is even. Hold input and A stationary while returning B right to its first blank in n moves. Hold three updates from that blank scan, then advance input alone to n+1.

Elapsed time with no output and a live state is

    2p+n+2(n−p)+n²+n+3+1 = Q(n).

On F the first right scan is pending too late. On G consume U in 15 right moves to its true wall. Hold input and A there and at n respectively, making 30 traversals by B between its blank at n and base 0 over the intervening ones, 30n updates including launch on the first wall scan. Hold 269 actions and emit 1 on the accepting action. This costs exactly

    Q(n)+15+30n+269+1 = Q(n+15).

Neither work origin was sensed. Every retreat write is subsequently checked by e. This does not imply those writes are necessary for a different program. For j<n the first visit to j+1 takes j+1 updates if j<p and 2p+j+1 otherwise, at most 3(j+1). For n≤j≤the actual length it takes Q(n)+j−n, below Q(j+18+h) for the R163a tag length h.

### Loss and scope

At p the key is fresh and the approach is a new record. All observations, including actual logical time, coincide. In [E166a](cycle166.md)'s scout the true F suffix is followed for D moves. At p+D the physical head sees the F wall or the first bit of U on G. On G the head turns left. No renewal is eligible during the full-speed retreat, since the logical position is strictly decreasing within a range smaller than P. After H logical actions the physical coordinate is p+2D−H against p−H logically. The literal repayment holds both work heads and walks back 2D actions. Any further debts only delay acceptance. At the true G wall its anchor residue differs by 15, so the one-key wall gate cannot serve it even with remaining credits. The first wall on F instead occurs after p+D actions with the key unspent. Taking any cutoff below n, including the required minimum for the relevant policy, is possible by increasing L.

This realizes the exact-position loss even with both tapes moving and all writes checked. Unlike [L191](../L/cycle191.md)'s menu obstruction, even a single correct answer serves both words here if dispatch is changed. The list is supplied locally, **not** shown to exhaust a guarded PB horizon. Other words can give batches. Later launches on revisits, a different gate, or recompiling this regular family can escape the example. Thus an argument from the guard or a genuinely different intervention is still needed. This does not refute PB ⇒ Many or give a bound against arbitrary acceleration, FP selectors or PV₁ proofs. The padding comparison in `doc/plan/pv1_fixed_clock_speedup.md` §6 and the different machine assumptions in [Ben-Amram, Christensen and Simonsen, Theorem 2.1](https://cjtcs.cs.uchicago.edu/articles/2012/7/cj12-07.pdf#page=6) do not supply such an argument.

**Control.** Python 3 checks token lengths, phase exclusion, arithmetic and debt, not the full transition table. Expected E192 468.

```python
U='000010100101001'
M='000010100101011100101001'
assert M not in U*3
checks=0
for D in range(69,301,3):
    t=(D-24)//3
    z=15+(t-15)%5
    assert z in (5+5+5,8+8,17,5+5+8,5+14) and t>=z
    for L0 in (100,200,300):
        L=L0+(L0+D)%2
        p=len(U)*L+len(M)+1
        n=p+D-1
        for H in (4*D,4*D+1):
            assert n%2==0 and p>H+1
            a=2*p+n+2*(n-p)+n*n+n+4
            assert a==(n+2)**2 and a+15+30*n+270==(n+17)**2
            assert p+D-(H-D)-(p-H)==2*D
            checks+=1
print('E192',checks)
```
