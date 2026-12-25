# X201 · Reconstructing the cut at a known clause ordinal

Cycle 201, X for PI, [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), original [marked v1](../Z/cycle32.md) inclusive square. External arguments. No priority assertion.

## X201a · Independent audit of [A198b](../A/cycle198.md) and [PI-164](../../proofs/rewind201.md)

Pass both conditional results. An earlier hidden suffix scan, ambiguous restoring displacement, incorrect emission or lost prior success would falsify this audit.

* At the first forward completion of the earliest marker the last full approach retains its already crossed portion as a suffix of the current trie node. Truncating a trie node on a backward move preserves this invariant while still inside. Every actual hit is sound. After leaving to the left, the next full approach must rediscover this first occurrence. Inside the marker track physical offset exactly. Overlaps after the first match have no effect.
* In A198b the lead bound is 2D. While inside marker mode a sticky flag comparing each logical scan with the first changed position suffices. A logical head never leads the physical one. In particular no scan of the changed position occurs before physical detection or upon resetting to its left. For the original maximum test a first visit to the anchor forces the wall within D actions by R178 on the admitted branch. Keeping the current and previous D-block suffices. Positioning and earlier debt cost ≤2D+B₀≤n. The service still needs scout protection.
* PI-164 leaves e undisturbed on every unadmitted path, including the pending right scan and a possible output on halt. The clamped depth lower bound is sound by monotonicity. For t≤W steps, a start ≥W cannot clip on any left move. Replacing that start by W preserves every equality between visited positions, even on the pending scan. A consistency filter on writes cannot discard the actual path. Agreement of every surviving displacement sequence implies that reversing positions is safe on both tapes. When undoing update i the current trit to restore is its recorded scan, even if update i−1 wrote there too. Restoring it while departing for the next earlier position costs one action. Add the initial reverse move and final stationary restoration to obtain t+1 for t updates.
* At first arrival to the cut, the head has yet to see any suffix bit. On the substitute the same prefix execution reaches exactly the restored state. The shortened output agrees through **all** bits already printed by the opposing-unit extension argument on the original positive input under no batch. Thus suppress precisely d replacement emissions after the cut, irrespective of the prefix length. Even when the last suppressed emission coincides with acceptance, the final length and answer are correct. The charged excess is t+(t+1), below the three-bit saving. No timing bound on unlisted inputs or cross-run accounting enters. The [D94a](../D/cycle94.md) patch is compatible on the original short list by the same guard and leaves unlisted success through Q intact.

## X201b · Replace the first-marker condition by a bounded clause ordinal

Use PI-164's hypotheses except the marker requirement. Instead let J be a prebudgeted positive polynomial bound in the same parameters, and suppose each long listed cut follows clause number j with 1≤j≤J. Different words and replacements may use different ordinals. Require semantic shortening valid for **every** admissible prefix certified by these tests. Then the same batch conclusion holds. No bound on the length of the preceding clauses or number of appearances of that clause is needed. A missed first arrival, ambiguous reentry, or exponential dependence of the controller on J or W would disprove this extension.

**Count complete tokens.** Group raw bits into aligned triples starting at the left. Use the input coordinate modulo three and constant storage for the side of entry into the current token and the at most three bits observed there. A complete left-to-right passage of 001 increments the clause count, a full reverse passage decrements it, a same-side exit does neither. Holds and left-wall stalls preserve the registers. At each token boundary the count equals the number of closes to its left by induction, including a turn inside the adjacent token. On positive words every such close ends one clause.

Track the greatest count attained. At every new high j≤J flag the next scan as first arrival beyond that close. Unit-speed motion forces every earlier close to have been crossed. Reject this service on overflow above J+W. On a qualifying listed computation no overflow is possible before the cut or during the W-update tail.

**Several windows at once.** On each scan form the letter containing e's control state, input and both work scans, the two clamped depth bounds and the new-high flag with ordinal if present. Precompute each listed word's logged string from the flagged cut scan through the pending wall scan, inclusive. Use the prefix trie with longest suffix transitions on this chronological stream. Its state represents the longest suffix that is a listed prefix. Every complete matching suffix is obtainable from that state by following suffixes, so fix a terminal choice offline for each pending wall transition. The chronological stream never truncates on retreats. Each accepted suffix certifies first arrival to the correct ordinal, actual logged steps, and the precise tail since the outward path necessarily scans every intervening bit. PI-164's work test and rewind apply. No matching suffix means take e's own wall transition. A match on a short input is ignored.

**Reentry.** On the virtual suffix keep the counter at j. On exiting left enter the preceding 001 token from its right. A turn within this token and a subsequent right exit returns to the virtual suffix with count j unchanged. A full left passage decrements to j−1. Thereafter every forward exit reaching count j reenters at exactly the required location. This uses the physical prefix and the unchanged cut coordinate. No paid relocalization occurs.

The extra counters and bounded letter alphabet have polynomial size. At most k(W+1) letters are registered, regardless of how many windows overlap. Taking the table product and compiling all 36 rows with the marked widths stays polynomial before b is set. The cost bound is PI-164's without any extra native action. The construction removes the unique marker obstruction even for a long unary prefix followed by many identical closing clauses of bounded ordinal. Arbitrarily high ordinals with no marker, shortening, and the work and time certificates remain unresolved.

**Control.** Python 3 checks signed counting and flagged first arrivals on two aligned test strings with arbitrary partial turns. Expected X201 4374.

```python
from itertools import product
tests=0
for word in ('001000001','000001001'):
    for turns in product((-1,0,1),repeat=7):
        pos=entered=count=frontier=peak=0
        for move in turns+(1,)*9:
            if pos==9: break
            dest=max(0,pos+move)
            token=pos//3
            if pos//3!=dest//3:
                right=dest>pos
                if right!=entered:
                    count+=(1 if right else -1)*(word[3*token:3*token+3]=='001')
                entered=int(not right)
                if right:
                    assert count==sum(word[i:i+3]=='001' for i in range(0,dest,3))
                    if count>peak:
                        assert dest>frontier
                        peak=count
            pos=dest
            frontier=max(pos,frontier)
        assert peak==2
        tests+=1
assert tests==4374
print('X201',tests)
```
