# E174 · Charge a probe only at a new record

Cycle 174, E for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive Q and arbitrary verifying answers. Paper arguments, no priority or separation assertion.

## E174a · Independent audit of [Z170c,d](../Z/cycle170.md)

I pass both claims for unary D and H≥4D. A bogus suffix at renewal, a stale symbol on return, an unsupported arrival, or a later query requiring iterated widening would refute this review.

* At logical p the trie node spells a genuine suffix of the data strictly left of p. On the last approach from p−H to an anchor, every initial segment of its intended context is a trie prefix. Appending the next departed bit or dropping the last one preserves that segment as a suffix of the node. An arbitrary revisit does not have this completeness promise.
* At renewal from p with physical x<p+D the actual gap through x−1 comes from the frozen left record and confirmed right path. The current scan supplies x, even at a failed edge. While retreating after a mismatch, the unconfirmed cell stays beyond the gap. Reaching equality releases the old plan, including on a turn with gap zero. The current update can serve the original row. No physical scan from the wrong side of a hidden work origin is used.
* The right dictionary includes **every suffix** of each nominal D-bit word. At a true anchor the launch goal is the wall. A replacement on this outward leg must be from a larger position. Its confirmed node begins with the corresponding suffix's already scanned portion. Until the true wall the suffix is still present, including at a terminal with a final move onto the wall. Earlier plans cannot override a true first arrival since earlier launch positions were smaller. A wall visited before that arrival suffices. The estimate after any last renewal follows from [E166a](cycle166.md) with the actual H and launch lead.
* [R163a](../R/cycle163.md) bounds the later token-aligned first visit. The earlier position needs no token alignment. Subtracting Q(n−3) from Q(n) gives 6n+3. The charge D+2DC fits in n at the stated N, leaving even [PI-155](../../proofs/fork170.md)'s A(n). All candidate moduli, trie products and guards have polynomial bounds with only logarithmic dependence of the table size on b. Each negative answer is used only conditionally on a response turning a counterexample into k labelled errors. The arrays supporting the conservation argument can be explicit, including the final approach and factorial bounds. Nothing requires a proof of negative SAT.

## E174b · Repeated spatial copies or genuine first-arrival losses

**Conditional theorem.** Under PB keep Z170c's polynomial resources and horizon order. Fix positive unary k,J and D≥45+9 ceil(log₂ k), H≥4D. Take N=2Dk+2D+H. On the [PI-118](../../proofs/unknown95.md) list B through b use all F with n≥N. Its anchor is (p,t), where p=n−D+1 and t is logical elapsed time at e's first live scan of p. Its context W consists of the H data cells immediately to the left. Supply any one common polynomial logical observation as in E166b. In one polynomial horizon obtain k distinct genuine errors or these anchors with t<Q(n−3) and one of the following.

1. A table preserving all original successes through b and reaching the physical right scan on every long listed F by elapsed time t+D+2D(k−1), with only the corresponding e prefix emitted. All later service is available as in E166b.
2. On **one actual listed miss** there are J disjoint copies of a single anchor context W. Their ending positions plus one lie strictly below both the miss's own anchor position and W's anchor position. These occurrences need not be probes that lost time.
3. For one anchor a genuine old success loses its deadline on a probe table. It pays after a launch at exactly that anchor's position, time, context and observation.
4. For one anchor there are J distinct old successful words losing their deadlines on respective probe tables. Each pays after a context and observation match. The starting position-time pairs are distinct and differ from the designated anchor's pair.
5. One actual old successful word loses its deadline on respective probe tables, with J different matching payments as in 4, their H-bit contexts disjoint on the word.

In 3–5 the original success has slack strictly below 2D(k−1). Every chosen payment begins its charged interval on the **first logical visit ever** to that position and requires more than H−2D leftward displacement in H uninterrupted logical updates. The tables may differ between payments. None of these successful words counts as a failure. A shortage of outcomes at all polynomial bounds under PB, or failure of the record or cost assertion below, would refute the result.

**Increasing ranks.** Rank the different anchor positions from left to right, equal positions sharing a rank. Separate unequal anchor positions by a common small prime, and likewise unequal anchor times. The logical monitor of Z170c determines the rank, if any, whose position matches the current one modulo that prime and whose H-left context matches the current node. Start at rank zero. Before the first physical wall keep the running maximum over all such matches. Permit launch or renewal **only upon a strict increase**, still requiring all Z170c launch tests for a single matching anchor, including time, observation, known right segment and outward-target rule. Update the maximum even if those later tests fail.

There are at most |B|<k launches on every input. Pay every emergency in E166a and never stop for exhaustion. Even on arbitrary histories the total delay is ≤2D(k−1). If the current context is certified then it was certified on the first visit to this position, by the same last-approach proof as Z170c, since this substring really is a trie key. The residue on that visit was the same. Hence a launch is necessarily a first visit. This argument uses the record update **before** tests that could have failed on the earlier visit.

If a long B entry misses the stated scan bound, its first visit to p must have been suppressed by a previous match of rank at least its own. Otherwise either the wall had already been reached, or x<p+D and the true anchor's complete launch was available. Its goal dominates every earlier goal and subsequent renewals preserve it by E174a. Pay even a recovery due exactly at this scan before processing it. The earlier match occurred at a position y<p and used a context of an anchor of position p′≥p. Thus y differs from p′ but agrees modulo the current prime. Record y and both listed words.

**Refinement.** On a trial with all B bounds passing, use PI-118 labelled queries for an e success lost through b. An empty result gives 1 with the usual guard. A decoded loss has positive debt exceeding its slack. Retain one triggering launch and the specific anchor that authorized it. An exact pair gives 3. Otherwise record its unequal pair. Before each further trial separate every retained y from every unequal anchor position, and every retained success pair from every unequal anchor pair (one differing coordinate suffices). A retained success pair equal to another anchor pair would have failed the original simultaneous separation. A later y could equal the position of a smaller anchor but cannot equal the higher obstructing one. The recorded y values therefore never repeat on this branch, and retained success pairs never repeat on theirs.

Take more than (2H+1)(k²J+kJ²) trials. If the B branch occurs more than (2H+1)k²J times, pigeonhole on ordered listed words. On that missed word, greedily taking a position and discarding all within H deletes at most 2H+1 positions. This gives 2. Otherwise one anchor has more than (2H+1)J² success records. Either J words occur or one has at least (2H+1)J records. On this last word distinct pairs mean distinct positions because each was a first visit by the same original e. Thin again to get 5.

**Costs.** [Z115b](../Z/cycle115.md) supplies a prime polynomial in the unary parameters and bitlength(b+2) by excluding divisors of polynomially many nonzero differences through Q(b). A trial keeps one maximum rank and no bitmap of past matches. One product with the Z170c controller suffices. Compute records on supplied B and decoded successful runs offline, accounting for all replays. Include both halts, all 36 rows and new marked lengths. No query is nested inside the next. Fix b before B and allow one polynomial enlargement for PI-118 and R163 guards. FP gives the guarded construction given b. A first selector can be applied to the resulting table or a later wrapper. No verified selector is inferred. Earlier [E128a](cycle128.md) counted crossings between matching regions until overflow. Increasing ranks pay a bounded number of actual probes even without an occurrence bound. This replaces the time-only concentration alternative with spatial multiplicity. A long unary run can have many disjoint copies of a designated context. Try varying anchor positions while retaining the first-visit guarantee.

**Control.** Python 3 checks strict records against first visits on finite walks with arbitrary static ranks. Expected E174 174592.

```python
from itertools import product
checks=0
for n in range(1,6):
 for R in product(range(4),repeat=n):
  for steps in product((-1,1), repeat=7):
   z=best=0
   seen=set()
   for d in steps:
    if R[z]>best:
     assert z not in seen
     best=R[z]
    seen.add(z)
    z=max(0,min(n-1,z+d))
   checks+=1
print("E174",checks)
```
