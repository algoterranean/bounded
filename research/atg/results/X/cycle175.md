# X175 · One payment per anchor and two independent spacing bounds

Cycle 175, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), marked [v1](../Z/cycle32.md), any satisfying answer, inclusive Q. External paper arguments. The claims concern actual logical runs on a common list. No novelty or independence assertion.

## X175a · [Z170c,d](../Z/cycle170.md) pass

* The logical suffix register only needs to certify its displayed bits. On the final approach from p−H to a first arrival at p, the growing raw substring of the desired context is a trie prefix. Appending a bit and taking the longest available suffix retains this substring as a suffix. A left move deletes the last bit of both. This proves completeness at p even after earlier information loss.
* An outward launch stores the confirmed right segment. A mismatch at the physical head uses the actual current scan. Once turning left, the mismatched bit cannot be needed strictly inside the gap. In a crossing adjustment the physical head stays and the logical head catches it. On a renewal the new segment is read from the frozen left context, confirmed right segment and current scan. After the true anchor all outward renewals are to strictly larger targets. The remaining actual data are a suffix of the original D-bit record, so the **shared suffix trie** protects the whole approach, even if the renewing key's own prediction is wrong.
* A positive payment δ from position q and initial lead a occurs only after H logical actions with no intervening renewal. Let d be the distance from q to the actual turn. Then a<d≤D. There were d−a outbound and H−d+a return movements. There was no crossing adjustment or physical left clip, as either would have ended the gap. Thus for net logical displacement Δ,

      H + Δ + δ + a = 2d.

  In particular Δ<2D−H. A paid launch matches its own H left bits but need match only the known initial right segment of that key. One must not infer a full right match. A later violation of a guard for an empty query is a witness for all failed labels. This last implication does not assert the emptiness was correct.

## X175b · Independent reconstruction of PI-157

For the E166b version below first separate all different anchor pairs modulo every trial prime. Thus equality with any anchor pair forces equality with the firing key's pair. The own-key conclusion in PI-157 can omit this preprocessing.

Use [E166b](../E/cycle166.md) with Z170c's polynomial parameters and one key per listed long word. Under PB retain the protected scout, batch and old-success alternatives. The remaining alternative can require J earlier charged launches on **one** listed F matching its own key's H-bit left context, at positions more than 2H apart, each with the displayed retreat on the actual e path. A disabled listed authorization without a prior matching payment, a repeated retained position or an unguarded loss would refute this claim.

Consume a key only on payment of the debt from its latest launch. Ties use a fixed order among available eligible keys. No consumption occurs on renewal alone. In preprocessing run the deterministic policy with full masks through Q on each listed entry. The number of masks seen in total is at most 1+|B|² by monotonicity. Recompile with exactly this dictionary, disabling future authorizations after a missing update. This decision is made at the payment and never delays the recovery. By induction it reproduces every listed path through its deadline. Every input incurs at most |B| payments, including a possible final missing update.

At the first logical arrival at pᵢ=n−D+1 on F, all earlier launches had strictly smaller positions. Before a physical wall visit the actual lead is below D. Any boundary payment finishes first. If its key is available, the certified left context and known right data match and some eligible plan to the same target must start. The shared suffix trie guarantees reaching the wall, unless a halt yields the extension batch. The bound tᵢ+D+2D|B| is within Q, so preprocessing through Q suffices. Failure of that bound requires a prior payment on this very key at q<pᵢ. Its entire H-step logical interval precedes the anchor, even if payment was due exactly at the anchor.

Use primes greater than 2H. Then q≡pᵢ modulo the trial prime makes pᵢ−q>2H. In subsequent trials exclude all prime divisors of pᵢ−q−j for |j|≤2H for this same key. None of the differences vanish. Retain one failure per failed listed check, or, when checks pass but preservation fails, one actual paid pair on a lost success. For the latter apply E166b's exact-pair exit or exclude matches against every anchor in later trials. After kJ+J such trials one listed key has J records or there are J distinct old-success pairs. The windows on the same F are disjoint in logical time by unit speed, regardless of trial order. Sum their logical retreats only. The debts occurred on different tables.

## X175c · Space the actual left-move counts as well

The [PI-157](../../proofs/debt175.md) success variant also passes. For a nonexact pair retain just one coordinate whose difference from its own key is nonzero. Congruence puts this difference outside the H-neighborhood. Excluding that coordinate neighborhood for future uses of the same key suffices for separation in the pair, even if the next retained differing coordinate changes. Use 2kJ trials for the two types and fewer than k possible keys per type. The same argument works with the larger radius W below.

For arbitrary additional unary W≥2H one can require the listed positions and also the numbers of actual logical left displacements before those launches to be pairwise more than W apart, and that far from the respective anchor coordinates. Require the count of successful logical left movements modulo the trial prime to match the key. Input clips are visible. At a retained launch its count is strictly below the anchor count because the next H actions contain at least H−2D+1 such movements. Its position is strictly smaller too. Take primes greater than W and exclude the W-neighborhoods of both retained coordinates against that key as above. All differences are nonzero by the preceding congruences. The other cases of X175b are unchanged.

Consequently pᵢ>JW and tᵢ−pᵢ>2JW since each left displacement must be balanced by a right step. New exclusions number O(kJ(W+1)) differences of logarithmic bitlength in b+W+2. The [Z115b](../Z/cycle115.md) prime bound fits one polynomial in the enlarged parameters and bitlength(b+2). Only one trial enters a table. Multiply the fixed products of trie, relative, age, residue and monitor registers by the sparse mask budget, filling all 36 rows with exact widths, marker and both halt destinations. All list simulations and labelled query witnesses are charged as in Z170d. The horizon can still grow with W. This does not force a batch.

**Control.** Python 3 checks the exact payment identity on small unclipped paths with arbitrary early turns. Expected X175 216.

```python
from itertools import product
count=0
for D in (1,2):
 H=4*D
 for moves in product((-1,0,1),repeat=H):
  for a in range(D):
   for d in range(a+1,D+1):
    x,p=a,0
    for i,v in enumerate(moves):
     if i<d-a:x+=1
     elif x<=p+1 and v==1:break
     else:x-=1
     p+=v
     if i+1>=d-a and x==p:break
    else:
     delta=x-p
     assert delta>0 and H+p+delta+a==2*d
     assert moves.count(-1)>=H-2*D+1
     count+=1
print('X175',count)
```
