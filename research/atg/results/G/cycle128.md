# G128 · A cost of preparing dense blocks, with a matching example

G, Cycle 128. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), Q(n)=(n+2)² inclusive, any satisfying assignment. Mathematical results for independent review. No separation hypothesis. Compare [G127b](cycle127.md), [PI-140](../../proofs/grammar127.md) and [G125](cycle125.md). The classical ingredient is the crossing-sequence method, e.g. [Katz, Lecture 5, §1.1, Theorem 1](https://www.cs.umd.edu/~jkatz/complexity/f05/lower_bounds.pdf#page=1). The proof below instead reconstructs actual output blocks by local simulation including separate input and work coordinates. No priority claim.

## G128a · A small dictionary or a physical preparation cost

Fix any valid q-state e, and s a sufficiently large multiple of 40. Put

    g=5s/4,    p=s/8,    b=ceil(log₂((q+1)(s+2)^8)),    r=floor(s/(8b)).

There is a list D(e,s) with 2|D|≤3^(19s/20), computable in poly(q,s)·2^O(s) time. It applies simultaneously to every consecutive s-update block on every actual execution from blank work tapes. The object tested is the chronological word of s trits written on tape two. Allow arbitrary actions of all three heads, arbitrary inputs, arbitrary precomputation and reuse. The same statement holds with the work tapes exchanged. An escaping word with no cost as specified below would falsify it.

Let I be the interval of work-one cells **scanned** in that block. Enlarge I on both sides by j cells, clipping at zero, to get J_j for 1≤j≤p. Examine all updates from initialization through the block that scan work one in J_j. Call them local to j. Count

* T_j local updates,
* U_j distinct input positions scanned at those updates, including sentinels,
* E_j episodes of consecutive local updates, and
* C_j incorrect predictions of the second trit on local updates, predicting the last **local** write at that same second-tape address, or blank if none.

If the word is outside D, then for **every** j one has

    T_j > s²    or    U_j > g    or    E_j + C_j > r.

**Proof.** Enumerate the following descriptions, retaining every length-s substring of the local write sequence for work two from each successful simulation.

1. Specify the size of J_j (at most g), whether it contains the work origin, and the ordered input contents restricted to the U_j≤g sampled positions. Use g binary bits and polynomially many choices in s for the actual length and sentinel locations. Encode the size of the ordered set of work-two positions scanned on local updates (at most s²), and whether it contains its origin. Distances between disjoint sampled intervals are unnecessary.
2. Use at most r items. Each episode item gives the entering state, left or right endpoint of J_j or initialization at zero, and the ranks of the two other heads in their respective sampled sets. Each correction item gives a local update number at most s² and the true trit. Include a terminator or pad unused slots. There are at most 3qgs²+3s²+1 choices per slot, fitting b bits. Separate episode and correction lists by item types. When r=0 no positive length episode is described.
3. Simulate up to s² local updates, retaining every local work-one write while away, and recording work-two local writes by rank. On leaving J_j ignore the outside run and resume with the next episode item. No outside update changes a work-one cell inside J_j. Within an episode the input and second-work ranks move one step, stay, or clip using the indicated sentinel or origin. Indeed two consecutive actual scans one cell apart always have consecutive ranks. A movement to an unscanned destination on the last update of an episode requires no further rank. Apply a correction on the indicated scan before executing the row. Unobservable output needs no prior transcript. Stop before an impossible scan, retaining the already produced prefixes. There is no need to know the global clock.

Induction reproduces every local update under the three small bounds. The target block is consecutive even in the concatenated local history. There are at most poly(s)·2^(5s/4+br) substrings, counting multiplicity. Since 11/8 < (19/20)log₂3 the list fits with a flag for all sufficiently large s. All tables are explicit. This also proves the bound for unrestricted trits throughout tape one.

## G128b · Charging preparation and compiling the light case

Suppose tape two advances from the start on fresh blanks and the input and work-one head stay synchronized. Then C_j=0 and U_j≤g for all j. An escaping word forces at least pr work-one scans within J_p **strictly before** the block. Indeed if T_p>s² then T_p−s≥pr. Otherwise each J_j has at least r+1 episodes. At most one per j is initial. Each other episode starts after crossing inward over a boundary of J_j. These crossings are distinct across j by unit motion, since clipping at zero creates no crossing there. All have occurred by the first scan of the target block. Their destination scans are strictly earlier because I lies inside each J_j with margin ≥1 except at the wall where inward crossing is impossible. Hence at least pr local updates precede the block. The same bound holds under arbitrary head motion if C_j=0 and U_j≤g. For example synchronization can be replaced, for this lower bound, by work-input displacement ≤s/40 throughout the history and taking j only through floor(s/10), giving floor(s/10)r in place of pr.

For polynomial q in s this is Ω(s²/log s). More generally if h escaping blocks on one run have enlarged intervals overlapping at most a times at each coordinate, that run takes at least hpr/a updates under the same small-input and zero-correction conditions. Each timestamp is charged at most a times. No independence of the written words is required. A shorter run satisfying these hypotheses would refute the bound.

**Native consequence.** Choose s a large fixed multiple of bitlength(m+k+2), m full marked length, k unary. Suppose every completed aligned s-block of advance writes on successful traces has some j meeting all three small bounds. For example in the synchronized fresh case this follows when each advancing update moves work one by one actual cell and every work-one edge was crossed at most floor((r−1)/2) times through advance, since each interval has at most two boundary edges. Choose s large enough for r≥3. This also covers highly revisited narrow portions whenever one surrounding interval has few entries and ≤s² local updates. Use the dictionary of G128a in [A127a](../A/cycle127.md), with its synchronized advance, stationary visible return heads, arbitrary return rewrites, and halting or work-independent exit. Pad to d=19s/20 trits, including origin flag, normal blank encoded by blanks (add one blank word if needed, by the strict gap). The auxiliary budget 2(s−d)+6≤s holds. The currently filling block stays raw in control. This preserves all promised successes and saves floor(B/10) on each eligible certified silent 2B trip by A127a. The [PI-135](../../proofs/marker121.md) exterior collision test still applies. No claim guarantees enough certified trips. A mismatch on a promised successful block is impossible, and using a semantic premise about successes requires its verification in any verified transfer.

There is no online enumeration charge. For this logarithmic s the entire dictionary is constructed externally in polynomial time and every lookup is installed in the full marked transition table. The implementation inherits A127a's cursor exchanges, activation on the first return scan, and emission on the last update, without alphabet change. The method differs from PI-140 in permitting arbitrary initial local ternary content when the earlier cost of supplying it was too small. It does not turn the charged preparation time into saved time.

## G128c · Matching order and a failure of naive summation

For every large s multiple of 40 and 1≤h≤s there are polynomial-size native tables attaining all 3^s words in each of h distinct write segments on successful inputs with unique answers. Preparation followed by these segments takes O(s²/log s+hs) updates under synchronization and fresh advance. This matches G128b's preparation order for one full-range segment, and refutes a sum of h separate Ω(s²/log s) preparation charges for repeated data without an overlap control. A missing reachable word, untimely halt on these test inputs or superpolynomial control would refute the example.

Use [G127b](cycle127.md)'s 2s freely oriented tautologies on name one. Process groups of at most w=floor(log₂ s) consecutive pairs. Shuttle from zero far enough to collect the two sixth bits of each pair in this group, keeping at most 2w bits in control. Return left past their destination interval on work one and write each pair modulo three into its corresponding coordinate in [1,s], preserving everything else. The last required data position is beyond the largest destination for that group. Return to zero. Each group costs O(s), and the stored possibilities are at most 4^w≤s².

Run h synchronized sweeps through sites 1,…,s, preserving the stored trits and copying them during each outward passage to the always advancing second tape, otherwise writing blank. Each sweep costs O(s). Fixed schedules make all addresses public. After the last sweep read a request for a copy, index and comparison trit via ceil(log₂(3hs)) further orientation bits after the data. Freeze on a padding tautology as in G127b. Move left on tape two from the fresh blank with a countdown to the requested address and answer the equality test on acceptance. An appended unit on name one forces that answer. The countdown and all schedule counters are polynomial and the full marked widths include all 36 scan rows per live state. The reverse time is at most the advancing time plus one. Append sufficient additional tautologies for Q, and fill off-format paths legally including premature sentinel tests. The schedule needs no input-specific advice.

For r≥1 and sufficiently large s, some actually attained word is outside the common G128a dictionary by counting. Choose that same word on all h sweeps. Their enlarged intervals coincide. The preparation can thus be reused s times while each full word still escapes. A compiler exploiting equality across sweeps might store it only once.

**Removing synchronization.** With independent input and first work motion, instead read each pair in sequence and advance work one only once per pair, writing the decoded trit. Return work one to address one and repeatedly copy as above, using stays on input. This takes O(s+hs) before the request. Tape two remains fresh through all the advance. Use the same request and unit. This is consistent with G128a because the sampled input footprint can be large.

The test families need not solve arbitrary other positives. Neither PB ⇒ Many nor the two independence objectives follows. Next test whether one can redirect the paid crossings into actual savings on the same successful trace even when a later exit requires a different suffix. No literature priority claim. PI-97 remains a reproduction.

**Check.** Python 3 tests the enumeration slot bound, crossing charges on finite walks and packed schedules. It does not verify the full compiler.

```python
from itertools import product
n=0
for s in (40,80,400,800):
    for q in (1,37,s**8):
        assert 3*q*(5*s//4)*s*s + 3*s*s + 1 < (q+1)*(s+2)**8
    w=s.bit_length()-1
    assert 4**w <= s*s
    for j in range(1,s+1,w):
        t=min(s,j+w-1)
        assert (2*t-1)*24+6 > t
for moves in product((-1,0,1),repeat=9):
    pos=[0]
    for a in moves:
        pos.append(max(0,pos[-1]+a))
    lo,hi=min(pos[7:]),max(pos[7:])
    sets=[]
    for j in range(1,4):
        inside=[lo-j<=x<=hi+j for x in pos]
        sets.append({i for i in range(1,len(pos)) if inside[i] and not inside[i-1]})
    assert sum(map(len,sets))==len(set.union(*sets))
    assert all(i<7 for i in set.union(*sets))
    n+=1
print("G128",n)
```

Expected G128 19683.
