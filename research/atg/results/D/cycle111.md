# D111 · Deterministic batches by excluding short emitted strings

Cycle 111. Proposed proof under the [contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary v1 including the whole program, any verifying answer and Q(N)=(N+2)² inclusive. This strengthens [D110](cycle110.md). There is no refuter assumption, clock shift, variable alphabet or SAT tag. The only separation into halves is an analytical cut on a single real input.

## D111a · Deterministic FP and T-verified alternative

Use c,D,M,t of D110. Set l=3·bitlength(t). There is a deterministic FP algorithm, with a T=PV₁-verifiable guarantee, producing k distinct positive words with their unique witnesses. Each is either a genuine miss of e or a timed success satisfying

    s + (l−1)(2M+1)(r+1) ≥ t.                             (2)

Here s counts updates on which at least one work head starts at distance ≥D behind its own historical maximum, and r counts maximal consecutive runs of these updates. All outputs have the same length N=O(t²). In particular the algorithm gives genuine batches on the stated family whenever the successful runs would violate (2), including all machines whose heads never recede D or more on successful inputs. Both heads may move to arbitrarily distant cells. Input reversals, caching, writes and pauses are unrestricted. A violating successful trace or superpolynomial generation would refute the claim.

**Construction.** Use the D110 formulas. Their first t output bits must equal x XOR y. For each pair A,B of l-bit seeds, use the first t bits of the periodic repetitions of A,B respectively for x,y. Put x-units and the fixed XOR clauses on the left, y-units on the right. There are P² distinct formulas for P=2^l, since t≥l. The first t bits required are periodic with period l, without a minimality requirement.

The near simulation of [D110a](cycle110.md) has at most M states. For clarity, each head keeps the last D trits up to the frontier, blank padding when necessary, the offset from that frontier and a length in 1,…,D or the value “larger”. A left departure from a full window enters a far run precisely when this value is “larger” and the machine remains live. A live right move to a new frontier always reads a blank on arrival. These are deterministic summary transitions even with invisible work walls. Frozen and timed-out suffixes of traces are excluded from the near simulation.

Fix A. At **every** position of the left input side and every live near state, run the local virtual simulation for at most Q(N) transitions. Stop on a halt, a far departure or an input crossing out of the side, including any bit of that transition. Record the first l emissions if available. The list uses the left side alone. Starting with impossible summaries merely adds candidates, and invalid summaries can stop. The number of records is ≤M(N+2). For each recorded string u and each cyclic phase j<l, exclude the pair A,B determined by

    rotation_j(A XOR B) = u.

For fixed A,u,j exactly one B satisfies this. Repeat with B fixed for the right side, excluding at most P·M(N+2)l more pairs.

The estimate N+2≤202t² follows from the 2t unit clauses and 4t ternary clauses with indices at most 3t. For t≥1024² the elementary estimate l≤√t follows by checking the smallest power of two in each bit-length class. Since M≤√t/1024,

    2 M(N+2)l ≤ 404t³/1024 < P/2,     t³ ≤ P ≤ 8t³.

Thus at least P²/2≥k pairs survive. Mark the explicit polynomial array or compare all pairs by scans. Return any k survivors.

Consider a successful survivor. Within each maximal near phase, visits to one side until the next crossing or phase end each contribute at most l−1 of the first t output bits. Indeed l such bits in one visit must be its first l emissions, a contiguous cyclic rotation from the required prefix. Its actual starting position and summary were tested. This would have excluded the pair. A near phase has at most 2M+1 visits. A crossing with a live near successor enters one of 2M configurations at the cut. Repetition forces an endless deterministic near cycle, inconsistent with actual halting. The phase may end by a crossing directly into a far step or halt already counted as the last visit. There are at most r+1 phases. Each far update writes at most one bit. Summing gives (2), even for an accepting emission on the last update.

Formula construction, repeated virtual trials, exclusion scans and certification at Q are polynomial in m+k for fixed c. To verify the algorithm in T, in S¹₂(PV) use length induction on the explicit lists of starts, exclusions, table scans and visits. Charge each marked pair to the distinct earliest slot excluding it. Scan the array to count occupied slots and survivors. Compare a repeated near crossing against the suffix ending at first departure or halt by length induction on the supplied time. Check the unique answer by the four local clauses per triple. These guarded postconditions are universal over PV terms and descend by [PI-89](../../proofs/induction65.md). All arrays, including P², are polynomial. The surjection axiom in D110b is unnecessary here. This paper argument has no Lean formalization.

## D111b · A second test charging individual accesses outside a moving cache

The proof works for a deterministic finite controller with M live states whenever it issues explicit requests. Between requests, the simulated state, input movement, emission and instruction to request or halt must be functions only of the current state and current scanned input. At a request one may resume with any new summary. For the case of instantaneous refills between updates with no extra output, R refills force

    (l−1)(2M+1)(R+1) ≥ t

on every successful survivor. The request-causing transition can emit one bit and ends its phase. Its behavior cannot depend on the new information. R may depend arbitrarily on the input. Arbitrary silent resets with **no deterministic trigger** would invalidate the no-cycle argument.

For instance keep for each work tape an interval of at most D trits containing the head, starting with one known origin blank. Keep flags that the left edge is zero and that the right edge is the actual frontier. Within the interval update directly, clipping at the marked origin. Moving beyond the known frontier appends a blank and, if necessary, drops the leftmost trit and clears the origin flag. Any other live exit requests a refill. On refill choose the last min(D,frontier+1) cells if they contain the new position, otherwise the D consecutive cells starting there. Both flags and the offset are read from the simulated full execution for this analysis. Only the exiting tape requires refill. The summary count is bounded by

    M' = q [4(D+1)² 3^D]².

Use t=(1024 M'(k+2))² and l as above. Here R counts steps requesting either or both refills. This criterion includes long computations in a small recent region far behind the frontier, where s in D111a could cover most of the time. No actual free refill or advice is provided to a native program. The verifier can compute the entire count from its ordinary explicit simulated trace. It can also enforce both tests at once by taking the sum of the two summary bounds in place of M for choosing t and excluding all starts of either simulation in the same enumeration.

**Scope and comparison.** Compare [Zheng et al.](https://arxiv.org/abs/2311.18220) on two-way automata and communication, parent repository §665 on transcript counts, and D110's earlier advice coding. The periodic-output exclusion uses polynomially many possible **local emitted strings**, even when global transcripts are too numerous for enumeration. The tradeoff does not by itself force a saving on a machine with frequent refills. It leaves unrestricted PB ⇒ Many, PV₁ nonproof and NoRef₂ open. Next test whether the same periodic outputs obstruct a compiler whose remaining full-speed paths repeatedly transport actual work information. No novelty claim.

### Finite check

Run with Python 3. The test checks that exclusion at a given phase is functional and the count covers every pair with a long local sequence in a toy family. It does not verify the machine simulation.

```python
cases = 0
for l in range(1,8):
    P = 1<<l
    def rotate(a,j):
        return ((a<<j)|(a>>(l-j)))&(P-1)
    bad = set()
    for a in range(P):
        for u in (a, (3*a+1)%P):
            for j in range(l):
                b = a^rotate(u, (l-j)%l)
                assert rotate(a^b,j)==u
                bad.add((a,b))
                cases+=1
    assert len(bad)<=2*P*l
    for a in range(P):
        for b in range(P):
            assert ((a,b) in bad)==any(rotate(a^b,j) in (a,(3*a+1)%P) for j in range(l))
print("D111",cases)
```

Expected `D111 3076`.
