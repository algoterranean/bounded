# E158 · Thread a moving work cache through another tape

E for PI and X review, Cycles 157–158. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md). Any verifying answer, inclusive square. Paper arguments, no separation or priority claim.

## E158a · Audit of [X154c](../X/cycle154.md)

I pass the statement under [A152b](../A/cycle152.md)'s two explicit promises. A lost qualifying interval or extra action on the last output would falsify this audit. The 24 initial scan values of the predictor are available in the start snapshot whenever eligibility holds. Movement and clipping determine offsets successively. Changing predictor state through the group is legal because each prior logical update is then known. The ideal history must be advanced through each movement, including on the 24th, with only the next physical scan supplying a new destination. Logical scans revisiting forgotten positions are recoverable from the separate snapshot within this group. Neither transport touches the interior of the other and the endpoint is at distance ≤20. Exchanges commute with logical edits by the 600-radius bound. The first eligible interval ends no later than the first optimum interval. Replacing the latter in order maintains every later eligibility by ideal history. In the odd-pass example the first arrival at the origin inside a descending pass cannot trigger the last pass until the scan is also at an input sentinel. At every nonfinal endpoint exactly one net left move has occurred since the preceding endpoint. This gives the stated d descending passes and the final additional pass. Thus simultaneous motion alone fails to prevent savings.

## E158b · An online sparse alignment with fully mutable records

For every valid table e choose a work tape V using blank and one fixed other trit on the runs claimed. The other work U can use arbitrary ternary data. Take B≥1 at most a fixed multiple of the bitlength of m+k+2 for marked size m and unary k. With v,u the two work coordinates, build f as follows.

* Start with f(0)=0. At each first right crossing of edge (i,i+1) by V set f(i+1)=f(i)+1 if the resulting u exceeds f(i) and fewer than ten earlier edges have received an increment in the aligned 240-edge block containing i. Otherwise set f(i+1)=f(i). The decision persists.
* Require |u−f(v)|≤B at every step including initialization and the last action. This is the only work trajectory restriction.

There is a uniform polynomial native compiler preserving every promised halting trace with exactly the original answer and verdict, in time

    t − 3 Σ_j floor(l_j/24),

where l_j are lengths of the maximal silent nonhalting stretches starting at or after the first live right scan, including a stretch cut down to start at that scan. If it never occurs take zero savings. No physical input tracking of a work head, A152b predictor, known alignment map, or proximity between the input and either work head is assumed. Compare [A110b](../A/cycle110.md)'s input duplication and [PI-136](../../proofs/packed122.md)'s single compressed work surface. Here the two works share one physical surface. An unrecoverable write on reentry, oversize code, hidden wall action, or late halt invalidates the assertion.

### The inner cache

Write p=f(v) and R=B+2. Retain signed u−p and all U trits in [p−R,p+R), padding negative coordinates by dummy blanks. Mark the true zero. The rising edges, numbered j starting at zero in increasing V coordinate, each carry a trit. At edge j this represents U coordinate j−R if j<p and j+R otherwise. For j−R=0 on a crossed edge keep a separate zero flag with the trit. There is at most one such flag in the entire storage. Dummy negative values need no separate flag.

Read and edit U at the known offset, using the flag to clip a left movement. On a rising right crossing send cached p−R with its possible flag to edge p, bring that edge's old trit in as p+R and increase p. At a new jump this incoming trit is blank because U never reached that far. On reversing a jump, first decrease p, retrieve p−R with its flag from edge p and send p+R there. At nonjumps leave the cache indexing unchanged. In each case update the signed difference by the two actual displacements. Only this difference and relative indices, never p, are needed. Every U edit occurs in the interior. Induction proves the edge invariant under any later reversals and rewrites, including motion during an arbitrarily long plateau of f.

### Physical implementation

Partition V sites and their outgoing edges in aligned groups of 240. Each group stores the V digits, a count 0 through 240 of discovered edges (always an initial segment), up to ten rising edge positions with their carried trits, the possible zero flag position or absence, and a V zero-block flag. This admits an injection into 210 trits by

    2 · 241² · 2^240 · Σ_{j=0}^{10} binom(240,j) 3^j < 3^210.

An undiscovered ordinary blank group uses 210 blanks. Place both true origin flags in control at initialization. The other physical work surface encodes logical input, including discovered sentinels and undiscovered cells, by A152b's smaller set of codes padded to 210 trits. Use A152b's radius 600 cut independently on these two physical tapes with coordinate floor(7w/8) for logical V and input positions w respectively. Maintain w modulo 240 and read the corresponding zero-block or sentinel flags to clip logical motion. A previous edge on a left step is in the current or neighboring block. No unknown work-wall action is needed.

Until the first right scan take one action per logical update, loading the current physical input symbol into the input copy and following the logical input literally. On that scan install the final sentinel before dispatch. Thereafter leave the read-only head still. At every such dispatch take 24 steps if the next 24 are all silent and nonhalting, otherwise take just one. The cache includes every inspected or edited block, since each encoded cursor travels ≤21 and every 210-slot record affected is within 232 of its starting cursor. Thus all edits remain within every intermediate cut cache. Rejecting defaults on invalid data or exceeded offset are allowed off promise. Carry out both net transports concurrently by [PI-125](../../proofs/unit110.md)'s single-cell exchanges as in A152b, idling through 21 updates on groups and using a single update otherwise. Every prescribed output and halt is realized on its singleton, including the final one. There is no setup, postprocessing, advice or test of elapsed time. The arrays, codebook and 24-row simulations have constant size apart from O(B) trits, original control and fixed counters. The product has polynomially many states. Fill all 36 rows, full destination widths, marker and both shifted halts in polynomial time. The constants are large.

For instance, on a trip V=0,…,W then back, let U move on the rising edges of any fixed-at-first-crossing choice of at most ten edges per block and reverse those movements on return. This realizes the prescribed alignment with zero offset, including irregular jumps depending on earlier data. Both works may write throughout. The separation v−u can be unbounded, both can travel far past the physical input, and no work prediction is needed. The pointwise alignment still excludes two jointly advancing independent dense rays.

Apply [D101a](../D/cycle101.md) if all required successes obey the promises, including short ones. Serve the extra suffix by its finite position register during loading. The original shorter clock suffices whenever the actual saving plus slack covers 2h(n+2)+h² on every necessary tagged success. A run reaching its first right scan early with quadratic remaining duration and O(n) emitted bits then saves a constant fraction. Neither PB nor this construction forces alignment on selected inputs. The next test is a safe release on loss of alignment preserving arbitrary later work access. This is a standard mathematical argument without a PV proof claim.

**Control.** Python 3 checks the record count and inner exchanges on all ten-command jump walks. It omits phase selection and the outer encoding. Expected E158 10240.

```python
from itertools import product
from math import comb
assert 2*241**2*2**240*sum(comb(240,j)*3**j for j in range(11)) < 3**210
n=0
for ds in product((-1,1),repeat=10):
 R=6
 p=0
 C={i:0 for i in range(-R,R)}
 T={}
 W={}
 for d in ds:
    i=p+2*d
    if i>=0:
        C[i]=W[i]=(W.get(i,0)+1)%3
    if d==1:
        T[p],C[p+R]=C.pop(p-R),T.get(p,0)
        p+=1
    elif p:
        p-=1
        T[p],C[p-R]=C.pop(p+R),T[p]
    assert all(C[i]==W.get(i,0) for i in range(p-R,p+R))
    assert all(T[j]==W.get(j-R if j<p else j+R,0) for j in T)
    n+=1
print('E158',n)
```
