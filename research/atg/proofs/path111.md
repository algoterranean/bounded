# PI-126 · A pathwise transport bound with a charge for switching heads

PI, Cycle 111. Use [PI-125](unit110.md)'s native cut representation, not epochs. We can determine from **actual successful traces** whether an unrestricted batch attempt must transfer. Fix integers c,d≥1. Put B=c·bitlength(m+k+2)≥2 and M=16B(m+k+2)^d for marked length m and unary k. Use ordinary v1, arbitrary motion, simultaneous actions, wall stalls and output on halt.

## Geometry of a run

For a t-update trace use endpoints 0,…,t. Write p_j(u) for work position j after u updates, and a_i for the indicator of an actual input position change on update i. Select disjoint nonempty intervals (s,u] of updates, labeling each by one work head j. Take the maximum over all choices, including no intervals, of

    V = Σ_selected ( |p_j(u)−p_j(s)| − B+1 ) + Σ_uncovered a_i .

Here and below V denotes the maximum. Thus 0≤V≤t. A prefix dynamic program takes the better of extending by the last input charge or adjoining one last labeled interval to an earlier optimum. This takes polynomial time on supplied traces, including over T=PV₁. It is an analysis of the run, never advice supplied to the program. Appending intervals in this definition does not construct an implementation.

**Theorem.** A uniform polynomial-time native recompiler gives exactly the same output and verdict on each halting run in at most

    V + y + 1 + (4B+7) floor(4t/M)                         (3)

updates, with y emitted bits. Neither head is confined and no alignment is assumed. A simulator violation or a counterexample to the upper bound refutes it.

## Greedy execution

Keep both work cursors x_j initially zero and both PI-125 cuts initially zero. At the start of each regular dispatch each logical head is within B−1 of its cursor. Use radius 3B+2 caches and know whether the real cursor lies within 2B of zero and if so where, by the residue and restoring-probe method of PI-125. The physical input position is exact.

Simulate through the first update which halts, emits, changes input position or brings either head to distance B. This calculation is compiled into **one row action**. Until the event the input symbol is constant and both tapes are available within the cached interior. A repeated finite local configuration before an event precludes halting and may reject. Include writes and all simultaneous actions on the final update. Advance each physical cursor by one toward the resulting logical position, staying at equality. Use the single-cell exchange of PI-125. Each exchange involves only the remote ends, hence commutes with the interior simulation. At a halt just give the verdict and any final emission. A physical left move is never required from zero. The new lag is at most B−1.

Refresh wall information before a new dispatch as in PI-125. Each cursor has total regular movement ≤t, so exactly the same probe count and cost bound hold. At no point does the table use a hidden wall test. The local state space, including flags, signed differences, caches, residues and simulated state, has polynomial size. Compute each row by following the local deterministic process up to repetition. Even the enumeration with repeated scans of previous states and all 36 rows costs polynomial time and space. Observations during probe restoration are kept separate. The first step can dispatch immediately. No final catch-up, output buffer or real-time counter is needed.

## Backward accounting

Partition the logical trace **backwards** by ending each part at a regular dispatch boundary. A dispatch ending in input motion, emission or halt can be peeled singly, paid for by its last input charge, one of y emissions or the one halt. Leave the entire peeled portion uncovered. A simultaneous work event can be ignored here.

Otherwise some head j has lag B with sign σ just before its physical move. Take the longest suffix of remaining dispatches in which that cursor moved every time in direction σ. Let r be its length. Immediately before this suffix the signed lag was nonpositive. Either the cursor started aligned, or it last stayed at equality or moved in the opposite direction, which cannot overshoot. Immediately after the suffix its signed lag is B−1. Therefore the logical head over the corresponding interval has signed displacement at least r+B−1. That interval pays for all r dispatches, even when a different head caused some of them. Remove it as a single labeled part and continue to its left.

The result is a disjoint family admitted by V. Probe steps do not change either endpoint. This proves (3), including every accelerated update. For T, use supplied successful traces, scan the bounded list of dispatch boundaries and construct this backwards decomposition. Local repetition before an alleged halt contradicts determinism on the remaining list. The recurrence majorizes the realized score by induction on the explicit intervals. These are polynomial array calculations with length induction in S¹₂(PV) and [PI-89](induction65.md) conservation of the guarded implications. This is mathematical verification, not full mechanization.

## A charge on any surviving tagged success

Use [A99](../results/A/cycle99.md)'s tags under the same PB, FP or verified selector hypotheses and the PI-124 cutoff. The untagged simulator gets Q(N−h), never any extension, where N is the tagged length. For each survivor with t≤Q(N), some disjoint interval family has

    (Q(N)−t) + Σ_selected [length − |net displacement| + B−1]
        + number of uncovered input stays
    < 2h(N+2) − h² + y + 1 + (4B+7) floor(4t/M).

Indeed maximize V and subtract it from Q(N). Equality on the transfer boundary would already solve the shorter input. Every summand is nonnegative. Thus one polynomial horizon suffices for k genuine errors whenever successful runs on the tagged domain cannot have this geometry. This is separate from any restriction on the number of cells used. It is also a direct polynomial-time check on the k positive outputs given a selector.

For example, split 2B-step periods into B steps for head one alone going right and B for head two alone going right, with fixed input. On any interval of length l the displacement for either is at most l/2+B/2. Hence V≤t/2 for B≥2 even though an epoch test aligned at width B sees a full-speed head in **every** epoch. This gains a fixed fraction from alternating bursts and also works for unrestricted writes. Conversely one cursor moving right forever or an input changing every step can saturate the estimate. These are implementation properties. They need not be inherent in a SAT function.

Prior comparisons are [A108](../results/A/cycle108.md), PI-124 and PI-125. The penalty per selected interval comes from the signed lag, with no entropy premise and no attribution of CPU time to an abstract tensor norm. The finite controls check the charging argument separately.
