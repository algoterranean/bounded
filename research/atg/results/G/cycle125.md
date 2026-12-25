# G125 · Information in the first-emission transcript

Cycle 125, G for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md). Both trit work tapes, output on halt, inclusive Q(n)=(n+2)² and any verifying answer. No separation premise. Mathematical review and extensions of the PI-138 proposal. Compare [R123](../R/cycle123.md), [G124](cycle124.md), [D17](../D/cycle17.md) and [the Hadamard calculation, p. 11](https://jakobnordstrom.se/teaching/CoCo26/lecturenotes/NotesLecs20-21.pdf#page=11).

## G125a · Independent review of the proposed PI-138 rectangle

I pass the first-emission argument with two explicit conventions. Form fibers over **all pairs emitting by Q**, even if the final computation fails. Use extrema of cells actually scanned, excluding a destination reached on the last transition unless scanned in that leg. Chronology is by leg. Within each leg list incoming trits by tape and coordinate, not the private order in which extremal points are discovered.

For t≥1 and M=2^t, realize IP(X,Y) as bit one of a unique satisfying answer. Use fresh names for X and Y. Fix X by sign-coded units, place a guard of L fixed tautologies on name one, then fix Y by sign-coded units. Use a fixed chain of AND and XOR gates (a copy gate suffices for one product), forbidding false rows by clauses and using name one for the output. Gate clauses may follow the Y region. Use all names consecutively. Length n=O(t²+L+1) is common, all fields except the private unit signs are public and every pair has an explicit witness.

Assign the initial leg to X and switch only on arrival at the opposite private region. The transition entering that region belongs to the current leg, even if it emits. End the computation for this test on its first emission. For each leg store the duration, both scanned intervals, both final work positions, next state including halts and continuation bit, with the last output bit. The next input coordinate is the near endpoint of the opposite private region. The public geometry has a prefix-free description using O(log(q+2)+log Q) bits per leg for a q-state table. Include all flags. Successive switches cross the guard so a trace of l legs makes at least l−1 full guard crossings.

Each scanned interval is filled by unit motion. For each leg and cell first visited there, geometry specifies its preceding visiting leg or virgin status. If ownership changes, record the trit after that preceding leg. Each party independently checks its own legs using its input, public scans, blank cells, its earlier histories where ownership has not changed and the declared incoming trits. Verify all outgoing trits required later by the other party and the exact geometry and emission boundary. Thus the accepting inputs of the two checks form a rectangle. Induction over legs proves its product is exactly the fiber, including adaptive work recrossings and the last possible emission. No post-emission trajectory enters the checks. Omitting unsuccessful final runs from the fiber could break the product. Encoding only varying trits among actual arrays extending the current public prefix is lossless and prefix-free, but this is a counting description, not a claim that a distributed online encoder knows those variations.

## G125b · A stronger aggregate bound tolerating a constant fraction of errors

Consider **any** prefix-free description partitioning the emitting pairs into rectangles on which the first bit is fixed. For any integer b≥0, if fewer than k input pairs are missed then at least

    M² − M·2^b − 4k

successful pairs have description length strictly greater than b. The same bound holds for a deterministic interactive protocol producing a constant public first bit on each such leaf, charging both speakers. A protocol can always append an announced bit. A violation on such a partition refutes the claim.

For a rectangle of area a, let e be its number of wrong first bits. The sign matrix H(X,Y)=(−1)^IP(X,Y) satisfies HHᵀ=M·Id by cancellation in any differing coordinate. Applying Cauchy–Schwarz to both indicators yields a−2e≤√(Ma)≤(M+a)/2, hence a≤M+4e. Summing over short records costs M·2^b plus **four times the total errors in their union**, as fibers are disjoint. Every wrong bit is a miss. The number of additional misses outside the union is at most k minus the wrong bits already charged. Subtracting both gives the displayed bound.

In particular M≥16 with M²≥32k suffices to give at least 13M²/16 successes longer than t−4. M≥4k is unnecessary. Even M² chosen between 32k and 128k works when k≥8. A larger t can pay for the geometry. With t a fixed multiple of bitlength(q+k+L+2) the whole family and all pairwise trajectories through Q can be enumerated in polynomial time. For any specified prefix-free assignment computable on this list in polynomial time, the number of leaves and all algebra above can be checked on explicit arrays, squaring Cauchy–Schwarz via a sum of squares. The guarded proof uses length induction and [PI-89](../../proofs/induction65.md) conservation, with no extra oracle for a protocol optimization.

## G125c · Eliminate overwritten trits independently of table size

Retain the geometry in G125a. Let D denote the number of incoming ownership changes in it, counting one per charged cell per leg. Use the following deterministic thinning rule. In a leg, every incoming cell of the other party is unknown until its first scan. At a transition with at most two unknown trits, tabulate the vector of next state, both writes, actual moves and emission over all possible unknown values. Effective moves are computable since the party knows the positions. If constant, use the common action without consulting the unknown values. Otherwise reveal the first unknown affecting the vector in tape order, restrict to that value and repeat. This queries at most two cells. All scans are followed by writes, so each such incoming cell is now known, even if the original trit was never queried. An identity write depending on the prior trit may still be charged. This is conservative.

Keep only the r queried positions among D and their incoming trits. To check a leg the recipient verifies exactly the selected queries and answers used by this rule, and the sender checks every selected trit against its history. Recipients can compute even the outgoing writes for cells whose incoming trits were erased. These two local tests again give a rectangle, since changing a deleted value cannot change the restricted action at that actual step. In particular a long scan over a second tape whose old trits are overwritten with constants irrespective of the scan contributes nothing to r.

For fixed geometry transmit r, the subset rank and its base-three values in

    ceil(log₂(D+1)) + ceil(log₂ binom(D,r)) + ceil(log₂(3^r))

bits. All combinations can be ranked by Pascal's recurrence on polynomial-width integers. Alternatively encode the thinned array over {absent, blank, zero, one}, omitting forced entries and paying two bits only at a branch in its prefix trie. These are separate prefix-free choices. One may take the shorter with a flag, since the choice depends on the whole thinned record, hence is constant on its fiber. One may not silently choose between this and an unthinned code if the choice splits a thinned rectangle. The bound G125b now charges geometry, genuine action exposures and their query pattern. Nonlinear work coding and shared computation are allowed. No multiplication by the number of repeated scans or hypotheses on the selected program are needed.

With identical geometry the branch count can reflect the exposure **addresses** alone. Neither this result nor the original one forces that many indispensable payload trits or gives a quadratic running-time lower bound. A next test is to bypass identity writes through multiple legs without an ownership message per silent relay. An unanswered data-dependent scan or nonrectangular thinned fiber would refute this extension. The exact PB implication and the independence targets remain open.

**Finite check.** Python 3. This checks the per-rectangle inequality for every nonempty pair of subsets when t≤3. It does not test machine simulations or the handoff protocol.

```python
n=0
for t in range(1,4):
    M=1<<t
    groups=[[x for x in range(M) if i>>x&1] for i in range(1,1<<M)]
    for A in groups:
        for B in groups:
            a=len(A)*len(B)
            ones=sum((x&y).bit_count()&1 for x in A for y in B)
            assert a<=M+4*min(ones,a-ones)
            n+=1
print("G125",n)
```

Expected G125 65259.
