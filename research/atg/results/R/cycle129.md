# R129 · Untagged late successes with genuinely different assignments

Cycle 129. R for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), original inclusive Q(n)=(n+2)², arbitrary satisfying outputs. No separation hypothesis. Paper proofs. Compare [R120](cycle120.md), [PI-134](../../proofs/passive120.md) and [G122](../G/cycle122.md). The change is to allow an intervention to lose an old success and extract a **semantic** constraint from that loss. All inputs below are untagged except the independent guards returning actual errors.

## R129a · An active check that charges every lost success

Take any valid q-state e, a list of r≥1 candidate assignments padded to M≥1 bits, and a group size g≥1 with 2^g bounded by a fixed polynomial in the supplied parameters. Write

    D(n) = 2 ceil(r/g) (n+1).

Permit any supplied finite trigger on the history through the first right-sentinel scan. Track maximum name v passively with overflow and current output prefix via the trie of candidates as in R120. On a positive input with v≤M, let T be completed updates before that scan and p the number of emitted bits. Include any work or input movement before this scan, even repeated visits to the same position. When the trigger fires, test the candidates in groups of g, restricted to the first v bits and requiring compatibility with that prefix. If one verifies, terminate successfully in at most

    T + D(n) + max(1,v−p)

updates. If none does, the original continuation is taken with exactly D(n) updates of delay. A disabled trigger or overflow has zero cost. A missed candidate, differing fallback tape or output, or an excess state or timing charge would refute the theorem.

At first sentinel recognition move left immediately, holding both work heads and rewriting their scanned symbols. Use n scans moving left to the left sentinel. On that scan move right and use n data scans moving right to return to the right sentinel. The forward sweep starts its parser at the known word boundary and validates all g rows by masks, tracking each literal and accumulating satisfaction. Thus the trip costs exactly 2(n+1). Success can start its remaining output chain on the arrival scan. Otherwise on that scan start another trip or apply the held original sentinel row, including any simultaneous emission and halt. The unobserved fallback configuration is restored exactly. r counts the actual rows and one can duplicate a candidate to reach a specified capacity. When no compatible leaf remains the implementation may still perform the same trips and resume e. Negative inputs are immaterial.

The table cost is polynomial in q, M, r, 2^g and trigger size. All work during a trip consists of finite-control changes concurrent with the input motions. There are two masks, unary-name and prefix counters with overflow, trie and output chains, a group index and the suspended control. No absolute clock, head position or length counter is required. Charge all 36 rows, both halt shifts and marked width. This bypasses exponential clause-prefix mask counts on wide clauses at the explicit price D(n). In particular a candidate-compatible success lost on an input with T+D(n)+max(1,v−p)≤Q(n) is impossible.

## R129b · Many actual late answers or timing dispersion

Assume PB. For every valid e of marked length m and unary k,J,M,L≥1 there is the following alternative within one polynomial horizon in z=m+k+J+M+L+2, uniform in the parameters. Take g=bitlength(z), r=k+J and D as above.

1. k distinct witnessed failures of e.
2. A witnessed failure F of e longer than L whose maximum v exceeds M, or that has no first right-sentinel scan through Q, or that reaches it with p≤v but T+D(n)+max(1,v−p)>Q(n), n=|F|.
3. A witnessed failure F longer than L with v≤M and the displayed cost ≤Q(n), accompanied by J **different positive words G solved by e itself**. They are longer than L and match F in maximum name, pre-sentinel state and both work scans, exact emitted prefix and first L raw bits. Each is solved at an actual time t satisfying

       Q(|G|) − D(|G|) < t ≤ Q(|G|).

   Either their pairs (length, first-sentinel time) are pairwise different and different from F's pair, or all pairs agree exactly with F's pair and the following stronger conclusion holds. In a supplied order G₁,…,G_J let a_i be the actual successful output of e on G_i, and a₀ the supplied witness of F. Then for i>j≥0 the assignment a_j **fails** G_i. Thus the matrix [V(G_i,a_j)] for 1≤i,j≤J is upper triangular with diagonal ones, of rank J over every field. Every subsequent row genuinely excludes all earlier answers, regardless of alternative solutions.

Failure of all three alternatives at every proposed uniform polynomial bound would refute the assertion. In particular this argument does not require long positive inputs to have a modifiable suffix or to be solved after tagging.

**Proof.** Use [PI-118](../../proofs/unknown95.md) at b, chosen below. Unless it already gives the batch, retain the provisional list B of fewer than k positive misses and the guard that any new witnessed e miss through b outside B gives a batch. Check pre-sentinel emissions against the supplied witnesses on B. A conflict gives the batch by [PI-134](../../proofs/passive120.md) using the opposite unit and k distinct tags. Excess length uses the first extra bit. If a long B word satisfies case 2, return it. Otherwise every long B word has a compatible prefix, v≤M and sufficient time for all r tests.

Use one active-check table as follows. On inputs of length ≤L use ordinary e and repair the short B words by [PI-127](../../proofs/merge112.md). The cutoff is detected by the saturating initial position counter of [D101a](../D/cycle101.md). Each short repair sees exactly the same output through length plus one as e, since the sentinel cannot yet have been scanned there and an earlier distinct repair preserves this prefix with a held halt. Any resulting miss must also defeat the table before repairs. Short misses now give the batch by the guard.

On a long input run e until the first sentinel scan. Trigger only on matching some long F in B in the specified control, both trits, exact prefix of output, maximum and first L input bits, and also the residues of length and first-scan time modulo a prime chosen below. Use the initial prefix trie of [PI-132](../../proofs/original117.md), the output trie of the B witnesses and simultaneous maximum and prefix checks from R120. Length modulo the prime is the net input displacement minus one. Track elapsed steps modulo the same prime. These are all concurrent row updates. Assign a match to the first such F, using list order. Its r candidates include **all** long B witnesses and the successful answers retained for this F below. Pad arbitrarily by duplication. With no long B words never trigger.

PB gives a positive miss of this table through b. A long B word cannot be the miss, since even if assigned to another F, its own verifying candidate is present and affordable. If the miss is also an e miss, use the guard. Otherwise it is an actual e success G on which the trigger fired. If G has different length or T from the assigned F, retain its pair for that F. If a candidate succeeded but the output chain was late, the original successful continuation needed at least max(1,v−p) steps, so t+D(|G|)>Q(|G|). If none succeeded, the same strict inequality follows by the exact fallback delay.

If both length and T agree then every compatible verifying candidate would have finished in time. All candidates stored for the assigned F of the common prefix qualify for testing. In particular the assigned F's own witness and **all earlier equal-pair answers for this F** have that prefix, so every one of these fails G. Retain G and the actual answer of e in this equal-pair list. This inserts a fresh G and establishes the triangular assertion. No claim is made that these actual answers are the only solutions.

At each round choose a prime avoiding one nonzero difference in length or time from each stored unequal pair to its assigned F. By the elementary prime count of [Z115b](../Z/cycle115.md), with fewer than kJ differences each of bitlength O(log(b+2)), the prime can be chosen polynomial in z and log(b+2). Trigger matching prevents repetition of that pair for that F. Thus after at most 2kJ+1 calls some F has J entries of one kind or a previous branch has ended the procedure. In both lists G differs from F.

**Uniform size and verification.** All marked costs are polynomial in z and log(b+2), including both residue counters, the assignment of each matching state to its first F and every group choice for that F. Candidate answers charged to the table have length ≤M, even when b is much larger. Long F and G words themselves are not copied into the table. Choose a fixed polynomial b in z sufficiently large to dominate the PB polynomial on this marked cap, absorbing each fixed power of log(b+2) by a larger power of z. Equivalently first fix a sufficiently large polynomial cap on residue values and then take the PB length bound for that cap, as in PI-132. The PI-118 query guard and other extension outputs have a further fixed polynomial bound in the same parameters. An FP first selector gives deterministic generation using its output-size bound. For a T=PV₁ verified selector, explicit loops over the group sweeps, held scans, witness lists and prime comparisons are length inductions on supplied arrays. Use the guarded conservation of [PI-89](../../proofs/induction65.md) as in PI-132. The internal assertion uses the triangular entry checks, without quantifying over fields. This is a paper argument.

This is an alternative to the identical-partner outcome for early bounded-name misses. Its late outputs are on the **actual unmodified** positive words. The timing split still permits arbitrarily late first scans, and the rank is on selected outputs, not on all possible ways of satisfying the same inputs. Neither PB ⇒ Many nor a nonproof is established. Next try to force triangularity on the different-time partners by paying part of each active check using a full backward passage already made by e. Compare the parent fixed-clock note §6 on the change of machine in ordinary speedup arguments. No novelty assertion.

**Control.** Python 3 checks the variable last-group cost, late inequality and the abstract triangular update. It does not implement the native observers.

```python
from itertools import product
count=0
for n,r,g in product(range(1,15),range(1,9),range(1,5)):
    D=2*((r+g-1)//g)*(n+1)
    assert D==sum(2*(n+1) for _ in range(0,r,g))
    Q=(n+2)**2
    for t in range(1,Q+1):
        for cost in range(0,D+1,2*(n+1)):
            if t+cost>Q:
                assert t>Q-D
            count+=1
for masks in product(range(1,16),repeat=3):
    used=1
    rows=[]
    for mask in masks:
        if mask & used:
            continue
        bit=mask & -mask
        assert all(not mask & prev for prev in rows)
        rows.append(bit)
        used |= bit
print("R129",count)
```

Expected R129 171465.
