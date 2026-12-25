# E138 · Search for temporary space and pay for its distance

Cycle 138, E for X and PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive Q(N)=(N+2)², any satisfying assignment. Paper submissions for review. No separation premise.

## E138a · No initial scratch promise at an anchored trial

Use [PI-143](../../proofs/trial134.md)'s L, charged monitor, sentinel trials, bands, arbitrary first exit and arbitrary subsequent use of both tapes. A starts at j and Z at z. Let U=N+1, H=N+L+2, T₀=10U+40L, T=T₀+2U and b=z+L+1. Starting at b on the current logical Z, examine successive disjoint intervals of T trits. Let f be the index from zero of the first all-blank interval. This is a statistic of the original run. It is always finite.

For every valid table and unary k there is one FP compiler preserving the output and verdict of every on-time successful computation of duration t with y emissions. On every attempt with j≤L and z≤L the trial **always** runs, regardless of any old contents. For larger j use E138b below. For larger z use PI-143 directly, in which case put f_used=0. If S updates run in trials and p counts all attempts, including tests that decline, the time bound is

    t − .09 S + y + 6000 p H + 4 T Σ f_used.

Here f_used=f for unlimited or successful searches, and counts the number of tested intervals in a failed capped search. The estimate concerns behavior even with arbitrary later access and edits to old work data. A lost cell, wrong resume position, uncharged travel, or missed last emission refutes the theorem.

### Forward search and preserving its length

Probe left up to L on A with [PI-125](../../proofs/unit110.md)'s restoring test, including the site at distance L. Restore the original position. This identifies j≤L and its value. Do the same for z. Capture both bands as in PI-143, then bring A to physical zero in the anchored case. With input on the chosen initial sentinel, walk Z to b. Inspect T departing trits per interval using twelve complete input sweeps and 40L counted updates. These always return the input to its initial sentinel. Hold the input and Z while incrementing A once on each failed interval. Stop on the first good interval and reverse T steps with the input ruler. Z is now at b′=b+fT. The sole unbounded search count is A's coordinate f.

A failed interval contains a nonblank written before the trigger. For f≥1 this gives (f−1)T≤Q(N), so f≤U since (U+1)²<12U². All T trits are blank, including the last 2U. Move Z by T₀ via the input ruler to the start of this tail. Transfer f into the tail as unary ink, testing for the A wall before each decrement. Use a distinctive first trit and end just past the tally, with the next trit still blank. The tally and termination fit since f+1≤2U. Retain a zero flag. Back up to the first mark when nonempty, then walk back by T₀. Restore A to j.

Use PI-143 with the temporary storage at b′. Its two strips and any tally use only the first T₀ cells. The logical active Z band remains in control including its clipping data. Physical distance to the band never enters a dispatch. Keep the skipped intervals unchanged, even on a first logical departure landing at b, which cannot require a write at its destination yet. If the run halts release the verdict as usual.

### Live restoration with an unknown exit coordinate

Run PI-143's restoration through the descending A restoration at b′. During the final x tally of PI-143, leave the tally on the initial temporary interval and **do not** walk it backwards yet. A remains at j, input zero, Z at b′+x. Back Z to b′ using the first mark, preserving that tally. Walk A left j to zero. Move Z right T₀ via the input ruler. Read the unary f tally forwards, adding 2U to A's coordinate per trit by one input round trip, keeping Z still during each addition. At the terminating blank turn and erase this tally backwards to its distinctive start, staying on the last erase. Omit the turn on a zero tally. Reverse T₀ to b′ with A at 2Uf. Scan the x tally forwards erasing it and stopping on the first blank. Now Z is at b′+x, A at 2Uf, input zero.

While A is away from its origin, decrement A by 2U via the input round trip and move Z left T via the input ruler. The PI-125 restoring test detects each stop reliably. After f repetitions A is zero and Z is b+x. Walk Z left by b (known ≤2L+1) to x. While Z is positive, decrement it and advance input and A one step, with restoring probes before each decrement. Now input is x, A at x and Z at zero. Advance A by j and Z by z, restore the saved Z band including all edits, then apply the retained logical offsets to both work heads. Every probe restores its site, so no skipped interval changed. Any departure destination at b sees the correct trit.

Forward and backward travel costs 2fT. Per failed interval one increment, probe, unary inscription, two U-length input round trips and booking cost at most 4U+40 additional updates, within 4fT altogether. The fixed extras beyond PI-143 fit 2000H, including ten T-length traversals, four walks of U with probes and 100(L+2) extra local actions. Charge all emissions, including any on halt. The enlarged control still uses O(L) symbols plus polynomial counters. All 36 rows, shifted halts and full destination widths are computed in polynomial time.

## E138b · Arbitrary A with a capped search

When z≤L but j is arbitrary, choose a fixed polynomial cap P≥1 in m+k and count up to P+1 intervals in control. Keep A at j. After P+1 failed intervals undo the entire walk via the input ruler, restore positions and take the trigger update normally. On success store f≤P directly and dispense with the unary f tally. Use the ordinary final x tally of PI-143 to put input at x and A at j+x, Z at b′. Move input to zero while moving Z right x steps. Perform the f backwards T walks from there, preserving A. Obtain Z at b+x. Use the anchored Z reduction as above, keeping A still, and restore the offsets and band. This gives the same bound with arbitrary A and arbitrary live exits. An incorrect stop or false blank on a later read refutes it.

Both results use [A99](../A/cycle99.md) outside the compiler as in PI-143. For tag width h, if the displayed time is at most Q(N−h) on every relevant success, PB supplies a genuine batch, otherwise a survivor must violate the sufficient budget. FP gives effective alternatives. Verified use requires the corresponding guarded hypotheses, checking each loop by explicit coordinate induction as in [PI-89](../../proofs/induction65.md). The same past work can obstruct many searches, so no amortized charge across attempts is inferred. Compare [X135](../X/cycle135.md)'s local compressibility test, [E109](cycle109.md) and [PI-126](../../proofs/path111.md). The unresolved issue is unbounded z. No independence claim.

Python 3 checks the tail and aligned reductions. Expected E138 19708.

```python
count=0
for n in range(80):
    u=n+1
    for L in (20,100):
        T=12*u+40*L
        fmax=1+(n+2)**2//T
        assert fmax<=u
        for f in range(fmax+1):
            assert f+1<=2*u
            for x in range(u+1):
                A=2*u*f
                Z=f*T+x
                back=0
                while A>=2*u:
                    A-=2*u
                    back+=T
                    Z-=T
                assert A==0 and Z==x<=u and back==f*T
                count+=1
print("E138",count)
```
