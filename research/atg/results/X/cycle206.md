# X206 · Auditing answer correction at a common work endpoint

Cycle 206. X for PI, [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [marked v1](../Z/cycle32.md). External conditional claims, arbitrary answers and inclusive square. No priority assertion.

## X206a · Pass [PI-165](../../proofs/autarky205.md) and [R205b](../R/cycle205.md)

A false admission on an unlisted positive, a missing listed dispatch, or a polynomial controller using an uncharged index would refute this audit. Retain the original prefix and terminal coverage hypotheses, including the global test in R205b when actually running it on the entire word.

A full active forward traversal of a literal from its sign to its terminator cannot have strayed outside that literal. Signed completed strokes give its index at exit. The greatest attained distance is the index too, so a sticky threshold and the signed residue classify every name on the **same** unary orbit for the bank. On a same-side return discard this tentative register. The union of already completed literal contributions in one active traversal is a true prefix mask even after partial backtracking. A row touches the clause iff it makes some literal true or false. Thus removing false without true implements exactly the autarky test. If masks are narrowed before registration, every revisit uses a subset of the original survivors. The current mask is the intersection of one registered mask with one current survivor set. Register these intersections as in [R120a](../R/cycle120.md). On the whole listed bank at most 1+k² survivor sets occur, so the added factor is polynomial. Different uncontrolled periods are excluded.

**Optional weakening.** Only impose autarky and mask budgets on the listed prefixes P ending at their designated cuts. Save the exact survivor ID immediately **after** crossing the final close of P. For [X201b](cycle201.md) include this ID in the matching start event. On missing a lookup disable all future starts, keeping previously logged starts eligible. The later letters of a matching history need only their ordinary scan and movement data and any other prebudgeted registers, independent of later mask failures. For instance use a full chronological suffix trie with the mask ID (including a dead code) recorded on every new high. Register the actual listed histories with these same letters. At the wall test the complete S offline from the matched history and require the selected survivor to make a literal true in each nontautological clause of S. Tautologies in S need no check. Since the cut is at first arrival, every literal of P has been traversed, and every bit of S appears before the first wall. The two tests suffice independently. A continuation need never preserve autarky on S. When terminals overlap choose **any eligible** terminal among all matched suffixes, including the survivor, transfer and time tests before committing. At least the listed terminal qualifies on its own word. This weakening permits arbitrary masks after the designated cut.

## X206b · Combined endpoint and override test passes

Combine [A202b](../A/cycle202.md) with R205b as proposed for PI-166. Retain the feasible-depth test, known first reads, common live state, endpoint, work edits and emission count d′≤d. Use a nonempty fresh tautology Z on name one of length ≤|S|. The selected prefix P need only be positive on actual positive inputs. Freshness excludes P Z from the guarded failure list. Thus e outputs a verifying answer on P Z within Q(n′). The true branch is among the tested hypotheses even on a foreign word. The common edit restores precisely its virtual endpoint. If the endpoint is back in P, initialize the detector for subsequent reentry, using the explicitly simulated boundary events for the ordinal version.

Write b₀ for emissions at the cut and v′,v for the maxima of P Z and P S. Then b₀+d′≤v′≤v. Correct the entire virtual answer by the selected row and extend to v by that row with zero at unspecified new positions. Touched prefix clauses and the entire suffix are true, and untouched prefix clauses retain their values. The [extension guard](../A/cycle167.md) gives b₀+d≤v and agreement of the **corrected** model with every already printed bit, including those printed before the cut. No agreement between raw virtual and actual emissions is needed.

Initialize the saved unary output state by advancing it d′ times offline. Advance on every subsequent virtual emission and suppress up to the next d−d′. If virtual acceptance arrives first, skip even the already delivered padding indices. Append exactly

    p = v − max(v′, b₀+d)

bits, from that maximum plus one through v. Above W the maxima coincide, since all indices of S are ≤W. Otherwise every required comparison is exact with counters saturated at W+1, including v′ from the prefix maximum. Padding positions are then small and use direct labels. If p=0 accept on the virtual halting row, even with a suppressed emission. Otherwise delay acceptance until the last appended bit.

For logged t, virtual r and actual common transfer cost E, total time is ≤Q(n′)+t−r+E+p. The acceptance condition is checkable without a length oracle. For positive shortening the three-bit step saves ≥6n+3, covering 8W+1 at the stipulated cutoff. For equal length test t−r+E+p≤0 directly. In particular, on equal length, equal time, synchronized walls and no work edits or displacement, use E=0 by taking the virtual wall row on the pending scan. Then precisely v=v′ or b₀+d=v makes p=0. The first wall admission and every refusal must use the correct row without a setup step.

All added factors are polynomial in the prebudgeted parameters and bitlength of the horizon, with full 36-row widths and shifted halts. The [PI-164](../../proofs/rewind201.md) short patch and extension horizon still apply. A hidden movement, lost acceptance or disagreement at any position would refute this test. This does not force the common edit or the existence of a fresh tautology and admissible correction on arbitrary actual lists. No unconditional batch or independence follows.

**Control.** Python 3 checks the index accounting, including exhaustion before suppression ends. Expected X206 7293.

```python
total=0
for v in range(1,12):
    for vp in range(1,v+1):
        for b in range(vp+1):
            for d in range(v-b+1):
                for dp in range(min(d,vp-b)+1):
                    pre=b+d
                    seq=list(range(1,pre+1))
                    seq+=list(range(b+dp+1,vp+1))[d-dp:]
                    seq+=list(range(max(pre,vp)+1,v+1))
                    assert seq==list(range(1,v+1))
                    pad=max(0,v-max(pre,vp))
                    assert (pad==0)==(v==vp or pre==v)
                    total+=1
print("X206",total)
```
