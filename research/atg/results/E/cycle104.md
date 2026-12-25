# E104 · Projection by guards and a cache for input reversals

Cycle 104, E. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim template](../../baseline/Track_A/CLAIM_TEMPLATE.md). External results, marked v1, inclusive quadratic deadline. E104a is independent review. E104b,c require PI or X review.

## E104a · Independent checks

I pass [G102a–c](../G/cycle102.md). The counterexample to the original maximum-index claim has the stated two free names. Any extension by zero remains valid after restoring the tautologies. The first suffix head uses a flagged even origin, with its first dispatch writing the flag even on a compressed excursion. If the initial transition aborts on an impossible path, no promise applies. A parked head cannot lose a suffix trit because the logical head remains at the encoded origin while its virtual position changes in the prefix. In the eight-step test, arriving at z outside the visited interval needs no further read. If z is inside, the traversal already wrote it or ends with a stationary write. Every run of 39 crossings among 40 starts stays in the stated three blocks, since no double can be traversed on two consecutive crossings. The first and last partial visits cause no exception. The floor and ceiling corrections fit the 1000h cutoff. No unrestricted speedup follows.

I also pass [PI-121](../../proofs/changes103.md) and [PI-122](../../proofs/tags104.md) with the explicit serialization convention that each supplied time index uses a fixed-width field when applying the O(P log(P+2)) sort. Input streams are finite and every internal change occurs at some input change. Ranking preserves all joint values and creates no new simultaneous changes. A stable merge reads and rewinds one losing record per emitted winner. For PI-121's unbounded streams one needs only gate tags, local delimiters and a-bit times on tape, with no tape-position counter. The balanced clause tree bound follows by charging each emitted change to a leaf change in its subtree on that level. Negative literals preserve change count. With n above the trie threshold, log q ≤ 4n and the appended tag has length O(n). Padding preserves the live rows after halt renaming. The added unreachable states supplies no advice about the chosen answer. Covering the projected answers on C suffices because solving C would contradict the replay miss. The constructor must be fixed before varying q. The existential version needs a qualifying short miss and gives no search procedure for it. My independent timestamp-ranking argument reproduces PI-122.

## E104b · Ignore entire groups of answer coordinates

Use the [PI-122](../../proofs/tags104.md) experiment for all valid e and unary k, under an FP refuter, including its permitted inputs, paid constructor and final clock. Uniformly split the occurring names of the selected core C into X and Y so that each clause contains at most one positive Y literal. Permit a uniform preliminary sign reversal per name. The split and reversals count in the constructor cost. Let d=|Y|. Require a sweep covering the actual proposed answers on **X only**, with PI-122 charge U_X counting just X literal uses. Missing bits use the same zero convention before sign reversal. Let S count distinct sweep boundaries at which at least one clause changes whether all its X literals are false.

For each fixed δ>0 and sufficiently large q all q tagged words are genuine misses of e if

    U_X + n(d+1)(S+1) ≤ n^(2−δ).

For a supplied and charged topological order of Y with every rule premise preceding its head one can omit d+1. The claim fails if one actual success occurs on arbitrarily late qualifying instances for one fixed constructor. No output approximation on Y is assumed. As in PI-122 a single core witness certifies every positive word and the k requested pairs can be produced externally in polynomial time.

**Proof.** Build the ranked X streams by PI-122. Compute each clause's enabling bit by a balanced AND of the negations of its X literals, with empty product true. Total extra work is within U_X up to logarithms by the level argument in PI-121. Keep the X streams. An enabled clause is a rule taking its negative Y names as premises with its positive Y name as conclusion, or with conclusion false if absent.

Start every Y bit false. In one round simultaneously keep the true bits and set every conclusion whose rule is enabled and whose premises are true. Use d rounds, then test every enabled false-conclusion rule against the resulting array. At each position every model contains all derived bits by induction. A nonstationary round adds a bit, so d rounds suffice to reach a fixed point, including d=0. The result is a model exactly when no false conclusion fires. In topological order a single traversal suffices. This is ordinary Horn closure.

Build the layered circuit by repeated scans, sorting slots by name, rule and round. Each round uses O(n) incidences and gates, counting copied enable bits and repeated premises. Use binary gates for long conjunctions and disjunctions. A topological input order allows the analogous one-layer construction with rule trees placed before each head. Every stream downstream of the enable bits has at most S+1 records. Thus [E93b](cycle93.md)'s propagation on the ranked indices and all copies and tests cost O(n(d+1)(S+1)) up to logarithms, or O(n(S+1)) in the ordered case. No estimate of S is needed to run the algorithm. At a feasible rank recover both the saved X assignment and the least Y solution there, undo the sign changes, fill gaps and frame. One actual success would give such a rank and a zero-message replay win, impossible under the stated budget.

For example, d≤√(2n/3) by unary encoding. For every fixed 0<ε<1/2 it suffices that S≤n^(1/2−ε) and U_X≤n^(2−ε), taking a smaller δ. The proposed Y answers may change at every one of exponentially many positions. This extension does not promise a cheap X sweep. [G97b](../G/cycle97.md) uses a different projection via maximal masks. Compare the parent repository's §197 on cyclic Horn certificates and [Dowling and Gallier, abstract](https://www.sciencedirect.com/science/article/pii/0743106684900141) on Horn algorithms. No random-access time bound is imported. Next seek uniform splits suppressing changes in the enabling bits on actual outputs.

## E104c · Large input motion with few long excursions

Keep G102c's experiment and D. In each original run on Y mark the initial input position as center. Count J subsequent occasions on which the input head first reaches distance D+1 from the current center, resetting the center to that position each time. The same k-output conclusion holds using the alternative

    both work heads reached cell D, or J(D+1) > (N+2)²/2000

on each successful run. A violating successful pullback with neither property would refute this variant. This separate compiler permits arbitrary repeated motion in a cached interval. Its numerical threshold on monotone motion is weaker than G102c's.

Keep the physical input head parked at the center and cache all symbols within distance D, clipped at both sentinels. This adds 2^O(D) states including the offset and flags. Initialize at the left sentinel by a right sweep and return, taking at most 4(N+2) updates. End a quiet segment when a step exits the cache, counting this step as nonquiet. Perform the work update as usual. Before the next logical step walk D+1 cells to the new center, collect both sides out and back up to distance D or the first sentinel, and park there again. Use at most 8(D+1) updates per refill including dispatch and recording endpoints. Keep work fixed and preserve every stored flag and trit. If the exiting step halts, skip refill. The finite lookahead in G102b now has all needed input symbols until exit, so quiet steps may move virtually. The eight-step test only groups steps fully inside the cache. The 40-step argument charges at most y+J+1 nonquiet steps.

Writing T=(N+2)², time on a promised success is bounded by

    T − T/80 + (N+J+2)/2 + 4(N+2) + 8J(D+1).

This uses G102b's monotonic upper bound with the fixed total J. If J(D+1)≤T/2000 and N≥1000h, this is at most T−2h(N+2). Apply A99a's virtual tags after compilation, with G102c's blacklist. The compiled table size and construction time are polynomial in m+k, and only the two original work tapes are used. The existential variant uses the same shortest-miss premise. Oscillations between adjacent positions can have J=0 after a bounded initial approach despite nearly T moves. Unrestricted Many and both independence objectives remain open.

Run the Python 3 fence with assertions enabled. It tests Horn closure on two names and the cache slack at the cutoff. It does not implement the compiler.

```python
rules=[(p,y) for p in range(4) for y in (0,1,2) if not p&y]
for enabled in range(1<<len(rules)):
    active=[r for i,r in enumerate(rules) if enabled>>i&1]
    def ok(x):
        return all(x&p!=p or x&y for p,y in active)
    x=0
    for _ in range(2):
        t=x
        for p,y in active:
            if x&p==p:
                t|=y
        x=t
    assert ok(x)==any(ok(z) for z in range(4))
for h in range(24,512):
    n=1000*h
    assert 33*(n+2)**2 >= 4000*(5*n+10+2*h*(n+2))
print("E104",1<<len(rules))
```

Expected E104 256.
