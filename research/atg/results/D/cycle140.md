# D140 · Choosing local permutations against individual misses

D for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), inclusive Q(n)=(n+2)² and arbitrary verifying answers except where a changed problem is named. Paper arguments, no separation or priority claim.

## D140a · Independent audit

I pass [L130b](../L/cycle130.md), [D133b](cycle133.md) and [R134](../R/cycle134.md) under their respective premises. A hidden dependence in a short stream, early failure to locate a sign on reversal, or incorrect correction on a final bit would refute this audit.

* In L130 the increasing arguments cost at least 3j(j+1)/2 strokes in bits plus 6j boundary bits. With the 15 fixed bits the minimum excludes other literals and additional clauses. The sole other shortest query has negative outer sign and least answer zero because the hidden word is nonzero. At n=u a used stream ends at (u+1)²+2u/3 below (u+2)². The next n starts at (u+4)². Exposure addresses strictly between squares and separate prefixes avoid direct hidden queries and unrelated stream collisions. Every shorter recursive query uses a shorter address, permitting erasure of the direct equality probes. The error sum follows by counting ≤Q(N_j)+1 guesses per table and fewer than 2^(1+floor(j/4)) tables. After fixing hidden words, the disabled bands keep a later tally slice out of the earlier evaluated answers. The powers (3/4)^b bound each finite machine test by conditioning, independently of dependence between machines. Computable summable tails permit a positive-cylinder path because every excluded event is decided at finite depth. These steps use the altered grammar and oracle instruction.
* In D133b backward activation at a terminal followed by signed stroke depth cannot mistake a partial token crossing for an extra stroke. Only a complete backward crossing to a sign at exactly r+1 locates the unique guard. One can then use exact addresses before any edited bit, even on immediate reversal. Counting emissions through r in product with the O(r²) control suffices for the XOR, also on the last update.
* In R134b the third bit one in a token followed by a stroke identifies 011, whereas from the other side the first two bits decide this test. A lost local classification implies a new full approach. Subtract the current negative occurrence on left arrival before indexing it. R134c's untouched true literals guarantee variant positivity and the original tautologies permit the pullback. In R134d equality at the right sentinel for j<h would make the third bit of 010 and that of 100 indistinguishable on the leftward return. The first two transfer arguments about variants require a single hard word against many simulating tables. PB quantifies in the opposite order.

## D140b · Sparse local inspections with no controller premise

Fix B≥18 bounded by a fixed multiple of bitlength(m+k+2), m the full marked length, k≥1 unary. Take unary P≥10B. A site of a positive word is the first bit of either of two kinds of adjacent **unequal** items occupying ≤B bits together. Allow two complete literals in one clause or two complete consecutive clauses. A site is eligible only at an actual three-bit token boundary. These conditions are detectable by reading forward through the two items, with no previous parser information on well-formed words. Optional restriction to either kind is allowed.

Assume PB. Let c=e or any uniform polynomial compiler retaining each original on-time success on its actual input. In one polynomial horizon in m+k+P+2 obtain one of:

1. k distinct actual Q-misses of e.
2. One actual miss with fewer than k sites mutually separated by **8P** raw positions.
3. A positive word Y on which e succeeds by Q and c succeeds at t≤Q, with

       Q(|Y|) − t < 2B v,      1 ≤ v ≤ 1 + floor(t/P).

   Here v counts actual paid inspections in the simulation below. In particular no added deadline appears in the assumption. A falsifier is a collision with the chosen list, an assignment-changing edit, a missing inspection charge or an invalid marked bound. No order is assumed on either work tape or the input. Compare [D129b](cycle129.md) and [R109](../R/cycle109.md). We eliminate their controller or reentry restrictions while charging the precise local access overhead.

**Select edits.** Fix horizon b as specified below. [PI-118](../../proofs/unknown95.md) gives the batch or a guarded list of fewer than k distinct actual misses of e through b. Test each for k mutually 8P-separated sites by greedily taking leftmost positions, which maximizes cardinality by exchanging the first member and inducting. If none escapes, assign one eligible site s_i to each word successively, keeping all chosen positions at pairwise distance at least 4P. Each earlier position excludes at most one of the k candidates. Prescribe the opposite lexicographic order from the two actual items there.

Pick a prime p>8P such that all s_i remain at circular distance at least 4P modulo p. To do this avoid prime divisors of every s_i−s_j+d for i≠j and |d|<4P. All these numbers are nonzero with O(log(b+P+2)) bits. There are only O(k²P log(b+P+2)) forbidden primes. Use the small-prime bound of [Z115b](../Z/cycle115.md), skipping the first 8P primes also. This supplies p polynomial in m+k+P+bitlength(b+2), including for an empty list.

**Image.** On any actual positive F sort the pair at each eligible position congruent to a selected position into the order prescribed for that residue. Distinct affected windows [s,s+B) are disjoint. The substitution preserves the exact assignment set including width, raw length and site validity within each selected window. In particular the image Y avoids **every** listed word. If Y were the i-th listed word then at s_i it would show that eligible pair in the prohibited order. An ineligible window of the source is unchanged and still ineligible, and a changed one has the required order. A pair extending beyond the B-bit window never qualifies. Neighbors cannot alter that test.

**Simulation.** Count input coordinate from 0 modulo p and modulo three by signed motions, correcting stalls. At a data scan in a selected window use its substituted bit. Compute the substitution when first needed. Keep one B-bit record, its residue and the current signed offset relative to the start s of its window, retaining it until the distance from that window exceeds P. Discard it then. Nominal windows may straddle either sentinel. If a nominal start is nonpositive the inspection detects the left sentinel on or before reaching it and leaves this window unchanged. No residue depends on the full input length.

For precision, from data position i in [s,s+B) first walk left to s or the left sentinel, then right through the last needed data bit or to the right sentinel, and return to i. If the start is invalid it suffices to return immediately. All distances within this operation are bounded by B. At a valid start the total number of edges is twice the span of the visited interval, at most 2(B−1). A final bookkeeping action for the last scan still fits 2B. On immediate right or left turnaround use the endpoint scan for the departing move. The suspended simulated state, both work heads and their trits are unchanged. No emissions occur during inspection. At the restored i perform c's row normally, including simultaneous output, halt and clipping. A window can be inspected again only after leaving its P-neighborhood. Another window is more than P moves away. This proves the stated v bound. All control products fit poly(|c|+k+p+P)·2^O(B) states, with 36 rows, marker, both halts and widened destinations charged. Compilation also scans the supplied list.

The marked size is thus bounded by a fixed polynomial in m+k+P+bitlength(b+2). Choose b=(m+k+P+2)^C with fixed C sufficiently large to dominate PB of that cap, since only powers of C and logarithms enter through b. A PB miss of this table at F gives Y and its verifying answer directly by sorting. An e miss there triggers the outside-list guard. Otherwise c succeeds and could only be lost by the displayed strict inequality. A selector gives FP generation of the alternative. For T=PV₁ the guarded comparison follows by finite length induction over the intervals, residues and simulation trace with [PI-89](../../proofs/induction65.md) conservation. Require a verified selector, compiler and separating modulus construction for verified use. The argument does not deduce either unrestricted PB ⇒ Many or independence.

**Computational consequence.** On an escaping success with ordinary time slack σ and certified savings δ of c relative to e, σ+δ<2B(1+Q/P). This applies on the same word regardless of its suffix. Unlike the suffix transfer the comparison can be smaller than the tag budget when |Y| is small relative to P. It can also be much larger. Increasing P enlarges the horizon. The next test is paying each inspection with actual accumulated credit and forcing enough separated local alternatives on the escaping errors.

**Finite test.** Python 3 checks greedy disjoint selection and the timing estimate on abstract windows. It does not prove the machine theorem.

```python
from itertools import combinations, product
checks=0
for n in range(1,10):
    for raw in product(range(2),repeat=n):
        positions=[i for i,v in enumerate(raw) if v]
        for sep in range(1,5):
            greedy=[]
            for s in positions:
                if not greedy or s-greedy[-1]>=sep:
                    greedy.append(s)
            best=max(r for r in range(len(positions)+1)
                     for q in combinations(positions,r)
                     if all(b-a>=sep for a,b in zip(q,q[1:])))
            assert len(greedy)==best
            checks+=1
for B in range(1,25):
    for L in range(1,B+1):
        for i in range(L):
            assert i+(L-1)+(L-1-i)+1<=2*B
            checks+=1
print("D140",checks)
```

Expected D140 6688.
