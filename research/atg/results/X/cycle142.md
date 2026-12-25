# X142 · Funded exits and unbounded scratch origins

Cycle 142, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), ordinary full marked [v1](../Z/cycle32.md), inclusive Q, arbitrary satisfying answers. Mathematical audits and proposal, without a separation assumption.

## X142a · Independent audit of [PI-146](../../proofs/funded139.md)

I pass the compiler and its path estimate. A wrong last emission, retained nonblank physical suffix at a retirement, startup overspend or score deficit would refute this audit.

For cut x+1, slot x gives logical x. For cut x, it gives logical x+R. Together with the cache these are exactly all R+1 cells needed. New data and reindexing depend only on the chosen row, including the new direction. A right exchange sets the cut to the new cursor, a left exchange to one above it. The last scan can move out of the window but has no write there. On an inactive tape a prescribed left step at its hidden wall requires an external event even if the literal move stalls. Holding that tape until this event presents no hazard since all earlier writes are at its original scan.

In startup let l be the old lag and s the dispatch length. The new lag is zero for stay or left, at most l+s−1 for right. When a single dispatch fills the credit the lag is still bounded by R−1. Centering can keep positive lag with no saving, but already has R units reserved. Simultaneous arrivals use the **maximum** lag through concurrent exchanges. An active head first reaching M cannot already have x=M before that dispatch. Hence the exchange putting x at M is necessarily rightward, even in the case of zero recovery time. Every physical slot from M onward has remained blank and the cache dropped there contains only virgin logical cells. A shorter recovery on the other tape may idle after alignment. No extra time is needed to set the new mode. On [X115c](cycle115.md)'s chain every dispatch has length one and startup remains aligned. The first head retires at no charge and subsequent motion stays literal. This removes that counterexample to preservation without supplying acceleration on the chain.

For a backward suffix of r like-directed cursor moves with sign σ the corresponding signed logical displacement is r+σ(l_end−l_start). At startup a right suffix starts at lag zero and ends at R−1. A left suffix ends at zero and starts at nonnegative lag. In centered mode a right suffix after a stay or left move starts at lag ≤B. A left suffix after a right move starts at lag ≥B. A preceding centered stay at positive x requires lag B, while a preceding stay at x=0 cannot precede a left move. Final lags are R−1 and zero respectively at the two active events. Subtracting B−1 pays r except possibly at the piece start where B extra suffices. Only one suffix can use that start. External events peel a whole dispatch by leaving all its steps uncovered, since at least the final step earns a unit. This proves the score comparison even with simultaneous events.

## X142b · Audit of [E138](../E/cycle138.md)

I pass E138a,b under the successful-run bound t≤Q(N). A false tally stop, changed old trit, or missed multiplier of f in restoration would invalidate the review.

Each failed interval contributes a preexisting nonblank and the last such interval forces (f−1)T≤Q(N). This gives f≤U even at U=1. The f tally in the extra 2U cells is separated from the x tally and both temporary strips. Keep the zero cases distinct, so that a search for the first mark is never launched in an empty tally. Reading the f mark and then its remaining trits deposits exactly 2Uf as A's position by complete input round trips. The decrement loop loses T of Z and 2U of A per iteration, with input restored at each boundary. It terminates at Z=b+x. The final walk from x to zero after subtracting b advances the input and A on each real decrement, keeping them stationary during probes. In E138b A already has its j+x position, so this final walk advances only input. A failed capped search owes all tested intervals in both directions. The three sweeps used for choosing, reversing and erasing tallies affect only temporary storage. All other unknown trits survive.

## X142c · Arbitrary z with a locally sparse color

Fix additional positive unary P,J polynomial in the original parameters. Extend E138a for j≤L and E138b for arbitrary j to **arbitrary z** with the same bound. Require only for f>0 that among offsets 0≤i<U divisible by P the initial Z trit at b+i agrees with the initial trit a at b at most J times. For the capped case the search limit still applies. This is checked at runtime. A late release, missed eligible search, damaged old trit or excessive table size would refute this proposal. Compare [X138b](cycle138.md)'s mutable origin certificate.

Record a on the first scan at b. Count matches on the **first** input sweep of the first tested interval, saturating above J. Complete that interval's test. If it is blank, use ordinary PI-143 directly. On excess matches with a nonblank interval, undo this one test and decline with one failed interval charged. Otherwise maintain the tally of matches modulo J+1 and the offset modulo P throughout all failed intervals. Save the two residues at the entrance to the first good interval b′, using a checkpoint before each test. No bound on the total number of matches is needed. Storage through b′−1 is unchanged by the trial.

Use the same recovery down to Z=b′+x with input on its chosen starting sentinel, A at 2Uf in E138a or at j+x in E138b. During the final forward x-step walk from b′, add matches to the saved tally according to the original **blank** values in that interval. In E138a ignore the ink while erasing those cells. In E138b the interval is already blank. Now undo fT moves on Z exactly as in E138. On each left step decrement the residue and on arrival subtract the matching indicator on the scanned cell before the next movement. Stays for the A wall tests do not count. Thus at b+x the tally equals the count in [b,b+x) modulo J+1. It is the true count by the initial test, since x≤U.

Continue left, moving input outward once per step and advancing A only in E138a. Stop on the scan whose corrected tally is zero. Every nonempty prefix includes the matching trit at b, so this scan is exactly b, even for x=0. Move Z left L+1 to z. Restore the bands and offsets as before, advancing A by j in E138a. The extra counters and checkpoints have polynomially many states. All classification happens on original scans and all 36 rows, destinations and halts remain charged. No hardware wall mark, knowledge of x or absolute z is used. The conditional PB and effective transfers of E138 apply with this modified test. Verified use requires the same trace checks plus induction on represented prefix counts, as in [PI-89](../../proofs/induction65.md).

The sparse condition concerns only U trits even for an unbounded search. A constant nonblank region can still defeat it for U much larger than PJ. Test richer admissible predicates before inferring any universal savings. Python 3 checks modular cancellation and stopping on a small abstract bad prefix followed by blanks.

```python
from itertools import product
checks=0
for n in range(1,5):
    for raw in product(range(3),repeat=n+3):
        for P,J in ((1,1),(2,2),(3,1)):
            def W(i):
                return raw[i] if i<len(raw) else 0
            def match(i):
                return i%P==0 and W(i)==raw[0]
            if sum(map(match,range(n)))>J: continue
            for x in range(n+1):
                r=len(raw)+x
                c=sum(map(match,range(r)))%(J+1)
                for _ in range(len(raw)):
                    r-=1
                    c=(c-match(r))%(J+1)
                assert r==x
                while c:
                    r-=1
                    c-=match(r)
                assert r==0
                checks+=1
print('X142',checks)
```

Expected X142 31023.
