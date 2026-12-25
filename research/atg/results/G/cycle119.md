# G119 · Constant length loss on an optimizing table

G, Cycle 119. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), original marked [v1](../Z/cycle32.md) and universal T=PV₁. All satisfying answers count. No complexity separation assumption. Paper proofs for PI and X review.

## G119a · A large set of simultaneous ordinary anchors with two short choices

Fix rational 0<η<1/2. Under PB at Q, every valid e and unary k≥1 have either a k-batch of genuine misses of e within one polynomial horizon or the following optimizer and witnessed records in one polynomial horizon. Take [PI-128](../../proofs/price113.md)'s table f with j≥1 errors, using a sufficiently large constant r. Let c be its [A99a](../A/cycle99.md) stationary shortening. Use only the two 24-bit clauses (+1,−1) and (−1,+1) in the original token notation. At least (1−η)j distinct errors F of f, also errors of c, can be matched to one nonempty positive G per clause, injectively in each column, as follows.

* All three words have the same first right-sentinel observation in c with [L114b](../L/cycle114.md)'s bottom convention. Include the state, both scanned work trits and **any fixed finite observer** of the preceding executed rows, updated by the policy without consulting future scans. At bottom take identical words. The observer may depend on the supplied table with a fixed bound on its number of states.
* For each G with assigned clause t, c fails on Gt through Q(|G|). Among the two columns combined at most j entries are actual failures of f on Gt at Q(|Gt|). Thus at least (1−2η)j entries are actual late successes of f, on different words, even after shortening. At least (1/2−η)j anchors have a late success. The missed interval has width exactly 48(|G|+2)+576.

An overlarge policy, noninjective matching or absent partner refutes the claim. This conclusion concerns f, not necessarily e. No global cleanliness of the two tags is assumed.

**Proof.** In PI-128 take P sufficiently large that the empty word is solved by f, hence also by c, and allow the observer's fixed bound B. At length zero use ordinary simulation. On a longer word, continue ordinarily until the first right sentinel. Use the observed profile to choose one of the three actions on that very scan, either ordinary continuation or one virtual clause, preserving the chosen mode on every return. The two initial counter copies and undecided copy can be multiplied by B. The remaining ordinary and two suffix copies need at most 1+2·25 copies. Thus the capacity is at most Cs for C=3B+51 with s as in PI-128. P can ensure Cs≤U. Choose fixed r so C^(−1/r)≥1−η. The lower challenger gives at least d=ceil((1−η)j) distinct misses through b on any such table. The upper guard on f covers b+24 since h≥24.

Use the least-filled bin loop of L114b, retaining **all** tagged errors. The occupied categories count raw words, independently of assignments. Until the sum of the minima over profiles reaches d, some returned miss adds a fresh entry in the chosen bin. At bottom it adds one entry in every bin. Outside-list f errors and failed guard calls give the original batch. No bin needs more than d entries. At termination match d entries in each column within profiles. The ordinary records are genuine f errors. Since the appended clauses preserve every assignment, each failed virtual simulation gives an actual f miss or a late success as claimed. Equal tag lengths make the two sets of tagged images disjoint. At most j of these images are f misses. If more than j occur, an outside-list miss gives the batch. This proves both counts, rounding upward as necessary.

With an externally correct FP selector use PI-128's guarded algorithm, replacing any guard violation by the original batch. A T-verified selector gives the guarded proof as in PI-128 and L114b by length induction on the bounded records and [PI-89](../../proofs/induction65.md) conservation. No formalization is claimed. Compare [PI-132](../../proofs/original117.md). The constant strip is obtained by retaining dirty tagged entries and counting them jointly. PI-132 has a different advantage of acting on e.

## G119b · A joint price over different clocks forces the top boundary

Take integer a≥1 with 2^a polynomially bounded in |e|+k. Write Q_i(n)=Q(n+24i). Assume a common polynomial first-miss bound on all tables at Q_a for these parameters. In particular a may be an arbitrary fixed constant. Choose C=54 and r a fixed integer with 2·C^(−1/r)>3/2. Set λ=3/2. Use base P≥|e|+k+2 and upper capacity U=CPk^r. Start b above the first-miss bound for U states and at least 100(k+1). For 0≤i≤a set b_i=b+24(a−i). At cap u=max(P,states(g))≤U count j distinct errors of table g through b_i at Q_i. Interpret the following as an existential comparison, without assuming an efficient search for the optimum.

If e has fewer than k errors through b₀ at Q₀, the joint minimum of

    u λ^(ri) j^r

occurs only at i=a. Consequently e has at least λ^a errors through b₀. The proof even gives the sharper 2^a result by using a prespecified sequence of capacities. A minimum away from the boundary or fewer errors than claimed would refute the corresponding statement.

**Proof.** Every count is positive by the top-clock bound. The price of e at 0 forces the minimizing u≤Pk^r and j<k. Suppose i<a. If the minimizing table emits anything in the first transition, k extensions of the empty word consisting of 1 through k copies of the opposite unit on name one are missed. These lengths fit b_i. Otherwise the empty word can be solved separately by moving from zero directly to position one while simulating the first transition and holding any halt. At the first data scan release a held halt or dispatch the actual row if aligned. If still at virtual position zero, park until catch as in D94a. On seeing a sentinel in place of the first data scan accept with empty answer. On nonempty words use one of the two virtual suffixes from G119a at the first virtual right sentinel. This costs at most 54 copies per state including the held halt and initial scan.

Each of these two tables at threshold i+1 has capacity ≤Cu. Their errors through b_{i+1} lift to disjoint subsets of errors at i by the two suffixes, since Q_{i+1}(n)=Q_i(n+24). Thus one has count at most j/2. Its price is at most C(λ/2)^r times the old price, strictly smaller. This is impossible. The top minimum is at least P λ^(ra), proving the claim.

For the sharper estimate, take a new upper capacity C^a P and choose b accordingly. The same two-table comparison, at levels i and i+1 and caps C^i P and C^(i+1)P, doubles the lower count per level starting from one at the top. Use b≥100·2^a to cover an early offending bit. This latter estimate also follows by tagging with all concatenations of a such clauses, as in [D101](../D/cycle101.md). It is included to diagnose the joint price, with no priority claim.

A constant additive increment gives only a constant lower count by this reasoning. Iterating the comparison through a growing number of levels spends an increment 24a, so it still requires logarithmic growth to cover arbitrary k. The price cannot forbid a minimum at the top. A next test is a no-shift replacement for a positive fraction of its matched entries, especially anchors F=G whose extensions return an answer just past Q(|F|).

**Finite check.** Python 3, assertions enabled. This checks disjoint-column counting and the price factor, independently of native compilation.

```python
count=0
assert 54*3**14 < 4**14
for j in range(1,129):
    d=(9*j+9)//10
    for dirty in range(j+1):
        clean=2*d-dirty
        assert 5*clean>=4*j
        assert 5*((clean+1)//2)>=2*j
        count+=1
print("G119",count)
```

Expected G119 8384. The general PB implication, removal of the constant clock loss and both independence goals remain open.
