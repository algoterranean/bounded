# E44 · An absolute linear gate allowance at bounded clause width

E, Cycle 44, revision 1. Proposed for review by PI and X. Use [the contract](../../baseline/Track_A/WORK_ORDERS.md), the [circuit sentences](../../proofs/circuits40.md) and the [L22 syntax](../L/cycle22.md). A clause has width at most w when it has at most w literal occurrences. This is a restriction on syntax. No change to the v1 unary names, bit lengths, empty cases or verification of all satisfying outputs. The circuits have free fanout and bounded fan-in. The construction uses no complexity hypothesis.

## E44a · The assertion

For each fixed standard w≥3 there exists a fixed standard positive integer C_w such that in T₀ and bare V⁰ both eventual lower bounds S and B of PI-49 with gate allowance C_w n are independent when A is restricted to width ≤w. For B, words failing the syntax including the width check are internally unsatisfiable. The bound counts gates including inputs, constants and output logic, with no charge in gates for the rectangular serialization. No universal fixed coefficient on logarithmic depth is claimed. One may add depth allowance h(n) log n with h tending to infinity as in PI-48. A refutation of the theorem would require some w such that every constant choice has one polarity of at least one sentence provable in one of the indicated bases.

The positive hulls of PI-49 use only width three. A guarded equality or inequality has the selector and two running bits, and the other guarded clauses have lower width. The padding with tautologies of eight and eleven tokens uses two or three literals of index one. Thus [L40a](../L/cycle40.md) and PI-42 apply as written. For the opposite model it suffices to realize the PI-48 success installation using at most C_w n gates uniformly in the **number J of requests** in a finite fragment. The starting length at which the bound holds can depend on J.

## The trial and the shared data

Use N=n/3 token positions, M the least power of two ≥√n log₂ n, and K a power of two chosen large in terms of J,w but **fixed before n**. Take n sufficiently large for M>2K. Use dyadic j≤N and the q=floor(N/j) multiples of j. Now group by **clause length**, including opening and closing tokens, in [j,2j). Every clause has some such anchor, possibly two.

Compute at each anchor the nearest opening on or before it and the nearest close on or after it, and the signs and literal ends between these markers. A description includes the width and w pairs of sign and name, padded by nulls. An ineligible position has a distinguished absent code. This is O_w(log(2j)) bits with names below 2j. The width check saturates at w+1. To see the gate bound use two aligned interval trees as in [X42a](../X/cycle42.md), keeping the last and first 2w+6 nonstrokes and their offsets, counts saturated. On a size-j node select the needed entries from the two child lists by saturated counts, inserting the half-block digit, at O_w(log(2j)) gates and constant depth per merge. Two adjacent blocks on each side and the central token suffice, using the left alignment ending just before the anchor and right alignment starting just after it. For the lookup of clause endpoints use separate nearest-opening and nearest-close summaries so a very wide clause is detected even if the nonstroke list overflows. Test for overflow within the endpoints by seeing a truncated list of at least 2w+3 nonstrokes in the clause. With valid local syntax an overwidth clause cannot hide behind truncated lists since the retained positions are nearest to the anchor. A boundary outside the two blocks makes that anchor ineligible. Reject bad syntax separately by the local tests of PI-48, including an overwidth flag at any eligible anchor. The empty conjunction passes. Empty clauses have no true literal.

Digit subtraction for lengths and interval checks costs O_w(log(2j)) per anchor, depth O_w(log(2j)). Over all scales this is O_w(n) gates and O_w(log n) depth. Every wire is shallow by direct bounded tests for fixed ordinals in intervals and truth tables on local O_w(log n) bits, including on invalid words.

**Small clauses, j<K.** Compute the set of occurring descriptions once. For d=O_w(log(2j)) bits use batches of H=2^d descriptions. Pad the final batch by absent entries. Add one sentinel per possible d-bit word to each batch. Sort 2H items by word, real before sentinel on ties. Use [Batcher sorting, Algorithm 4.16 and following sorting construction](https://disco.ethz.ch/courses/podc_allstars/lecture/podc_2on1.pdf#page=22). The merge has log₂(2H) comparator levels and the sort O((1+d)²), by recursively sorting halves in opposite orders. Each comparator needs O(1+d) Boolean gates to compare and swap. At each sentinel test whether the previous item is a real item of equal key. Undo the switches on these flags using the recorded swap bits. Every sentinel's original position now reports presence. Ignore the absent key. OR these results over batches.

The charge is O((q+H)(1+d)³) including routing. For sufficiently large n all the finitely many H are ≤q. Thus summing costs at most an absolute w-dependent constant times

    n ∑_{j dyadic} (1+log j)³/j = O(n).

There is no K factor in this coefficient. Although arbitrary sorting networks have problematic traces, here the local network depends on at most H d input bits, a **constant depending on the finite fragment**. All internal wires have nonuniform shallow truth tables. Aggregation uses only OR trees. For each trial use its dense assignment to evaluate each present small descriptor and conjoin the results. The total gates for this last step depend only on J,w,K and are eventually ≤n, and the same observation gives the needed shallow simulation.

**Middle clauses, K≤j<M.** Store the values for indices below 2M in each trial. For each of w literal positions gather the values at q addresses below 2j. Use X42a's forward matrix product with tile size r a rounded-down power of two comparable to min(√(2j),q,ceil(log₂ n)^12). Zeros mark inactive positions. Write δ=3−log₂7>1/6. The gate sum per trial including sign, clause and aggregation logic is at most

    C'_w n (K^(−δ/2) + (M/N)^δ + (log n)^(1−12δ)).

Indeed qj≤N, 1/q=O(j/N), and the two geometric tails of the X42 sum start at K and end at M. Choose K so J C'_w K^(−δ/2)≤1. The other terms tend to zero for each fixed J.

**Long clauses, j≥M.** There are O_w(n/M) literal slots altogether. Store one bit per slot for names ≥2M, computed directly from the supplied answer. The short names in these clauses are read from the dense record by ONE padded gather with O_w(n/M) queries into 2M cells. The same product estimate gives o_w(n) gates as all three tile parameters diverge. Pad the number of queries to Θ_w(n/M) even on inputs with no long clauses. Test equality of stored bits whenever two active slots have the same large name. All pair comparisons cost O_w((n/M)² log n)=o_w(n). Each clause is checked on its signed values. Thus even on arbitrary record data every passing trial gives a consistent assignment on all named variables.

## Emitting and installing

After all hit flags, select the **record** of the first passing trial in O_w(JM) gates. Expand the output only once. For every j apply the X42a scatter from q slots to an array of 2j bits, separately for each of the w positions. With payload one this gives name occurrences. With selected large payloads it gives the values for names ≥2M. OR duplicate sends within a tile by retaining only the first matching sender of a one, then OR tile outputs. Sum over scales as in X42a, including both geometric tails, to get O_w(n) gates. Merge arrays at a common address by OR, costing O_w(∑ j)=O_w(n). Use dense bits below 2M, zero beyond the greatest occurrence, and use the occurrence suffix OR to supply exact answer framing. Defaults on no hit are harmless. This final projection is shared. All matrices use X42's O(log log n) tile strips, and all other merges and one-hot routing have direct shallow simulations.

I checked X42a's wire simulation. Squaring the tile count is unnecessary, since each output row and column tile uses one block along the contracted dimension before any scatter aggregation. Each ground circuit with the original r×r products uses fan-in two and depth O(log r), so strip tabulation of each internal bit is valid. Global reduction is OR after within-block duplicate removal. The endpoint summaries are local fixed-rank tests and the reset scans depend only on the last reset. The same checks apply here. In particular evaluating earlier genuine accepting vectors while later trial inputs are masked requires no access to any unmasked later parity.

The record length is L=Θ_w(M). Installation with PI-48's b≈L^(1/20) needs O_w(J L b⁴ polylog L)=o(n) gates. Each target bit is a shallow test on the supplied pair, by the preceding endpoint rules. A passing trial always verifies. A record from that very pair must pass. The joint restriction, header shifts and one recomputed validity bit from PI-48 therefore still work. Circuit depth is O_{J,w,K}(log n). Every shared linear term has coefficient depending only on w, and for any fixed J the combined remaining o(n) terms and all finite tables can be absorbed in one additional n eventually. This yields a fixed C_w before the finite fragment. Compactness and the cofinal lengths are unchanged. A decision copy designates the hit output, keeping the wire values that project a verifying assignment. This proves E44a.

## Native scope and falsification checks

The native v1 table can still use E39a on a supplied pair, reading the raw tokens with explicit work head motions. This circuit construction relies on arbitrary fanout and shallow nonuniform offline truth tables for simulated gate values. Computing histogram membership by scanning for all finitely many small keys at fixed J could cost O_{J,w,K}(n) transitions, but that estimate gives neither installation of a native masked bank at fixed quadratic coefficient nor preservation of a dialogue on all short lengths. Even a perfect small-key scan leaves the dense record burden. H40-SQUARE and H44-TOTAL are open here. Dropping the width bound makes d no longer logarithmic and destroys summability of the displayed histogram cost. An alternative test would compress unrestricted short clauses into descriptions supporting a comparable bound.

Run python3 -B verify.py --lean from atg for inherited controls. The following tests only the sentinel marking and inverse switches, with an insertion schedule instead of Batcher. It checks all 625 lists of four slots with one absent marker and four valid keys.

```python
from itertools import product
cnt=0
for keys in product(range(-1,4),repeat=4):
    words=[(k,0) for k in keys]+[(k,1) for k in range(4)]
    swaps=[]
    for i in range(1,8):
        for j in range(i,0,-1):
            if words[j-1]>words[j]:
                swaps.append((j-1,j))
                words[j-1],words[j]=words[j],words[j-1]
    hits=[i>0 and tag==1 and words[i-1]==(k,0) for i,(k,tag) in enumerate(words)]
    for i,j in reversed(swaps):hits[i],hits[j]=hits[j],hits[i]
    assert hits[4:]==[k in keys for k in range(4)]
    cnt+=1
print(cnt)
```
