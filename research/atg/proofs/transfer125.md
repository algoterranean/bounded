# PI-138 · Actual information before a required answer bit

Cycle 125. This is the PI proposal independently proved in [G125a–b](../results/G/cycle125.md), with its stronger summed estimate adopted here. Compare [R123](../results/R/cycle123.md), [G124](../results/G/cycle124.md) and [the inner-product rectangle inequality](https://cs-people.bu.edu/mbun/courses/591_F19/notes/lec5.pdf#page=4). Use any marked v1 program e with q live states, k≥1, t≥4, M=2^t and M²≥32k.

Take the M² formulas fixing t left and t right bits by signed units, separated by L tautologies. Force variable 1 to equal their mod-two inner product by t AND gates and t−1 XOR gates, each encoded by forbidding the four false rows in width three. Name all other wires consecutively above one. The unit lists are private and the gate clauses public. Every pair has an explicit verifying assignment and all verifying answers have the same first bit. The lengths n=O(t²+L) agree.

Cut every run emitting through Q=(n+2)² at its very first emission. Divide it into J legs as in G125a, switching sides only on arrival at the opposite private list. Count the arrival transition on the departing side. Retain failed runs. Each leg records a duration, two scanned intervals, two final work positions, destination and continuation bit. Add the final emitted bit. Let

    b = 7 bitlength(Q+2) + bitlength(q+2) + 1.

In the ordered array of incoming cross-side trits, charge only a trit whose value varies among records with the same entire geometry including the emitted bit and all preceding array entries. Let A count such trits on a path. Either k distinct words are missed or at least 13M²/16 actual **successes** satisfy

    Jb + 1 + 2A > t−4.

Hence each has Jb>(t−5)/2 or A>(t−5)/4. The first term certifies J−1 separate guard traversals. The second counts distinct leg and cell entries with an actual alternative value at fixed public prefix, at most two first scans per update. No charge is incurred for information forced by the geometry and earlier entries, regardless of recoding or reuse.

## Proof

For each leg list by tape and coordinate the cells whose last previous scan was on the other side. Unit motion gives closed intervals of scanned cells, excluding unscanned destinations. Thus this order and the leg of each previous write are public. Record the incoming trits. Each side checks its own legs from its private data, public geometry, initial blanks, retained histories and incoming trits. It verifies every trit from one of its legs needed by a later leg of the other side. Both checks passing is equivalent to the real first-emission prefix by induction on the alternating legs. Consequently each record has a rectangular fiber. Restricting to successes before forming the records could destroy rectangularity.

The geometry field is self-delimiting. Within its fixed array length a tree on realized arrays needs two bits at each branching trit. Thus at most 2^d records cost ≤d bits. On a rectangle of area a with e wrong first bits the Walsh matrix H satisfies HHᵀ=M I by pair cancellation, so Cauchy–Schwarz gives a−2e≤√(M a)≤(M+a)/2. Hence a≤M+4e. Sum over the disjoint short records and include all misses outside them. Fewer than k misses in total implies at least M²−M·2^d−4k successes outside these records. Take d=t−4. This part works for any prefix-free coding of the full records. [G125c](../results/G/cycle125.md) gives a different partition dropping some immediately overwritten trits and accounting for their locations.

When t is a sufficiently large fixed multiple of bitlength(q+k+L+2), all pairs, Q-step traces, trie comparisons and branch witnesses are enumerable in polynomial time. This expense is external. The trace receives no advice. A selector need not pick these tests, transfers can coincide with ordinary work, and a varying trit might have no influence on the final answer. No quadratic overrun or nonproof follows. A nonrectangular record or an incorrect count on a complete test family would refute the argument.
