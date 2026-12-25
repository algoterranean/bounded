# X196 · Bounded multiplicity does not make passive release safe

Cycle 196, X for PI review under the [contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). External, [marked v1](../Z/cycle32.md), arbitrary answers. I reconstructed the PI's unary pumping argument. The original single base i works because a selector's occurrences always start at that i. Simply assigning different bases to different slots breaks this when the next occurrence depends on the instance. The fixed incidence construction below repairs that issue.

## X196a · Width four and at most seven appearances

For all positive s,q,k there is a single satisfiable v1 template H constructible in polynomial time in s+q+k, independent of the observer. It has only monotone clauses of width at most four. All nonsingleton positive clauses have exactly two copies of one name. Each such name occurs positively only in that clause. No name occurs more than seven times. Collapsing duplicate heads gives Horn.

For every deterministic one-way observer of ≤q states and each 3SAT instance of bit length s, polynomial time with the observer table produces k distinct v1 words with the same length, maximum and observer endpoint as H. Each is satisfiable exactly when the instance is. The observer can see the parameters and H when designed. Its transition rule during reading has only its state and current bit. Negation would give a parameter triple where no such H and reduction work. Check especially the link destinations, state at each changed stroke boundary, and polarity of guards.

**Fixed incidence.** Use a polynomial-size Boolean circuit with s input bits, witness bits and one acceptance output for the 3SAT verifier. For example unroll each step of its fixed polynomial-time single-tape computation into local three-neighbor configuration updates through a polynomial space interval with margins. Freeze halted states. Replace fixed local Boolean functions by fan-in two AND and NOT. For z=x AND y include (¬z∨x),(¬z∨y),(z∨¬x∨¬y). For z=¬x include (z∨x),(¬z∨¬x). Force acceptance, constants and each of the s bits by units. Repeat literals to width three. Gate evaluation in time order proves equivalence. Only signs at input units depend on the instance. Thus the cycle of occurrence positions of each variable is known before choosing the observer.

**A block per occurrence t.** Use labels starting above q. Give each t a disjoint interval starting at i_t with room for 2k consecutive subintervals of size q⁸ strictly above i_t. Its two selectors T_t,F_t both start with the base name i_t on H. In the following list each negative clause has a fresh guard j occupying a separate interval [j,j+q²]. Include fixed units ¬j and j+1 through j+q² positive. Here names stand for the corresponding variables.

    T_t ∨ F_t
    ¬T_t ∨ ¬F_t ∨ ¬j
    ¬T_t ∨ ¬F_next(t) ∨ ¬j
    ¬bad_a ∨ ¬bad_b ∨ ¬bad_c ∨ ¬j       once per clause (a,b,c)

The bad selector is F for a positive occurrence and T for a negative one. This sign choice is immaterial on H. Its positive pairs are true by setting every i_t true, all negative clauses have a false guard. Each i_t appears twice in its pair, twice in exclusion, twice among links and once as bad. After each clause in the display put one separate negative unit per displayed field as a length compensator. Each compensator has its own disjoint interval of width 2kq⁸+1 with base at the top. Add a final unchanged negative unit strictly above all intervals. Set all compensators and the final name false.

**Pump.** Simulate H. The map reading another 100 token has reached a cycle after q strokes from any entry, of period ≤q. Compute this period separately for every displayed field and compensator at its original entry. In variant h=1,…,k move T_t and F_t to the (2h−1)st and 2hth subintervals respectively. Each selector appears at most four times. Choose an increase divisible by the product of its occurrence and corresponding compensator periods, ≤q⁸. Every interval of that many consecutive integers contains a multiple. Increase each displayed guard by the product of its own and paired compensator periods, ≤q², landing on a fixed true name. Shrink every compensator by its paired increase. No fixed unit moves.

All changed unary lengths remain above q. Induction over fields preserves each endpoint, including all delimiters. The block lengths in bits match exactly since each stroke costs three bits. Distinct variants have distinct first selector names. Relative to a fixed variant the selectors now have distinct names across slots. The negative guards are disabled, so exactly one selector per pair is true, and truth of T propagates around every cycle. The four-negative clauses exclude precisely the jointly false triples. This proves equivalence both ways, allowing the unused coordinates of a full maximum-length answer to be filled arbitrarily.

The same proof covers any fixed r≥1 complete scans, each in either direction, by designing H with parameter q^r for a q-state observer. Take the product of a field's at most r traversal periods before all paired products. Backward strokes use the reversed token. Induction in scan order preserves every entry state on each scan, hence also endpoint-dependent choices of direction. This does not handle adaptive turns inside a scan.

## X196b · Even fewer than k service errors suffice

Suppose q,k are polynomially bounded computable functions of s, with parameters supplied in polynomial time. For every s assume an observer as above passing H and a polynomial-size polynomial-time service succeeding on all but fewer than k distinct passing positive words at that length and maximum. Then SAT has polynomial-size circuits. With uniform polynomial-time generation of observer and service, P=NP. A counterexample would meet these hypotheses and fail the stated decision upper bound.

Run the service on each constructed word, accepting if any output verifies. A yes instance has k passing positives. A no instance has none satisfiable. Advice consists of the actual tables or circuits and parameters, independent of the s-bit instance. All slot counts, labels, lengths and computation bounds are polynomial in s. For tables bounded polynomially in s+bitlength(b), one may choose q=(s+2)^C first with fixed exponent above that bound's degree, then b at least the template length and polynomial in s. This only applies when the hypotheses cover those b. A native service includes setup, physical work, output and halt by inclusive Q, simulated with polynomial overhead even through its last update. The reduction needs no speedup. Uniformity of a service alone does not give uniform generation of the observer.

This rules out a distribution-independent uniform passive shortcut under P≠NP. It does not refute [PI-162](../../proofs/combined190.md), whose repeated-large-name budget is real. The pure forward observation applies even with simultaneous fresh work writes when their behavior is finite-state and the pass bit uses only the finite state. Tape-dependent admission, unrestricted reversals and the actual list of a sparse e remain outside this result. Preserving only prior successes implies the sparse-error premise if e already has fewer than k misses through the horizon. Then e itself already solves all but those errors. A single sparse scale gives no uniform conclusion. No native PB counterexample or nonproof follows. Test next whether guards actually selected by PB exclude these templates.

Compare [L191](../L/cycle191.md) on formula-blind answers and [Darmann–Döcker, abstract](https://arxiv.org/abs/1603.07881) on bounded-occurrence monotone SAT. Neither comparison supplies an observer endpoint. No novelty claim.

**Control.** Python 3 tests all signs, two possible cycle structures and all selector settings on two clauses after guards activate. Expected X196 8192.

```python
from itertools import product
count=0
for nxt in [(1,2,3,4,5,0),(2,3,4,5,0,1)]:
    for signs in product((0,1),repeat=6):
        for truth in product((0,1),repeat=6):
            f=[1-a for a in truth]
            links=all(not (truth[t] and f[nxt[t]]) for t in range(6))
            bad=[f[t] if signs[t] else truth[t] for t in range(6)]
            ok=links and not any(all(bad[i:i+3]) for i in (0,3))
            equal=all(truth[t]==truth[nxt[t]] for t in range(6))
            assert ok==(equal and all(any(truth[t]==signs[t] for t in range(i,i+3)) for i in (0,3)))
            count+=1
assert count==8192
print("X196",count)
```
