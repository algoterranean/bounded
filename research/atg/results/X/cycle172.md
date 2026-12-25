# X172 · Measurement, trigger classes and sparse runs

Cycle 172, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive Q and any satisfying answer. Paper proofs, no priority claim. The clocks include the wall decision and halt.

## X172a · [PI-154](../../proofs/measure168.md) and [R171](../R/cycle171.md) pass

A stale trit read as a marker, late counter or missed increase would refute this audit.

* PI-154 keeps the current run no longer than the maximum after every stroke. Equality before another stroke is exactly the event requiring growth. A fresh tip overwrites an arbitrary trit before its first use. The reversed sign interval supplies that update even after the last stroke. At quotient zero the base is the only endpoint. After all resets the cost beyond n+2 is at most the sum of quotient lengths.
* In R171b let w be the bitlength of b+1. Starting a full block, if the true deficit is ≥w there is no growth through the initial unbroken sequence of at most w strokes. Otherwise its clipped value is exact. After any nonstroke the new trailing run is ≤w. Hence throughout the block a maximum ≥2w can safely be represented by 2w for this comparison. The one-block lag in the two binary counters is harmless. Applying the preceding descriptor on the first w raw data scans of this block recovers the **starting** values. Low-first subtraction with borrow emits exactly the digits of their nonnegative difference. Summing them with saturated weights gives its truncation at 2w. The all-stroke case subtracts w from that truncation and clips below at zero. This gives the next clipped deficit exactly. A reset uses the new capped maximum minus the exact short tail, clipped again. The first block writes zeros. Each return starts one cell past the last written cell, reads no uninitialized data as a digit and never moves left of the starting cell. A partial last block only needs its starting thresholds. Issuing a bit for each increase after l works on the concurrent data steps, with acceptance at the left sentinel. This proves exactly n+2 on n≤b for arbitrary initial tapes.
* R171c's completed literal events cross whole occurrences. Returning to the same side creates no signed count and exceeding U during a completed crossing certifies a genuinely large occurrence. The net count at any boundary is a prefix count, so temporary overflow implies total overflow. On the reverse sweep the final counted sign concludes a run already fully processed. Accepting there costs exactly n−a+2 with a indexed from one.

## X172b · [PI-155](../../proofs/fork170.md) passes

Take the scout c, observation and periodic controller fixed across the trials. Saturate l with overflow, and test compatibility and l≤v by the maximum capped at M before delivery. A spurious old loss, impossible simultaneous dispatch or overcounted prime witness would refute this result.

The sparse support sets are exact on every enabled path as residue sets. On B they uniquely specify actual support. The two time and length residues distinguish the corresponding listed values, and the capped maximum is fixed on each class. On other inputs disabled paths keep c. Each firing input belongs to only one trigger at its first physical wall. Hence independent safe choices, if available, combine with a sum of chain sizes and a fixed product of observation registers. A correct-length accepting path on c is repaired by substitution including the last emission. A fixed-length timer loses no old success of equal maximum since c already had to finish that suffix. Reverse measurement loses no old success with T+n+2≤Q. The short patch sees only the original pre-wall prefix through n+1 updates. Thus an impossible joint choice really gives both losses on one class and a length or termination failure of c there. The losses need not involve the same word.

In a smaller-maximum loss the alias for v lies outside the support by injectivity. In a larger-maximum loss take the new maximum. Separation excludes every integer through M and within W of the anchor support from the chosen foreign value's possibilities. For the fixed recurrent anchor, each of the 2W+1 neighbors including the value itself differs nontrivially from every anchor name. There are ≤M choices of anchor name and at most h prime divisors per difference. This bounds the directed outdegree by R and the average undirected degree in **each induced subgraph** by 2R. The resulting disjoint choices indeed mark different words. One nonzero coordinate difference bounds repetitions of a changed late pair by h, and R≥h. There are enough trials for 2J different late pairs before discarding at most J words. Only one prime enters each native table. Precomputation and grouped guard tests use polynomially many trials, with no need for a negative SAT oracle.

## X172c · Count runs rather than occurrences

For every U,C≥1 unary, label a literal occurrence by 1 if its name exceeds U and 0 otherwise. Ignore clause boundaries in this sequence. A passive polynomial-size controller reports the number of runs of ones if at most C and overflow otherwise. For a positive finite count, R171b can terminate in at most

    min(n+2, n−a+2 + 3U+12)

updates, where a begins the leftmost large sign. Arbitrarily many large occurrences in one run are allowed. A false run count or uncharged motion refutes this strengthening of R171c.

Use its complete literal events. Consecutive crossed occurrences are neighbors in the sequence or the same occurrence crossed back. Store the last label and direction, starting with a dummy zero to the left. On two forward events add one for a 0-to-1 pair. On two backward events subtract one for a 1-to-0 pair in traversal order. On a direction change the same occurrence was crossed again, so leave the count unchanged. Treat the dummy as an initial forward event. The register counts starts of runs through the **last crossed occurrence**, by induction on events. Thus overflow really implies more than C and the wall value is exact. Clause and partial-literal excursions create no extra events.

During R171b count a run as finished when a complete small literal immediately follows a large one in reverse order. Accept on the final such small sign or the left wall, whichever finishes the test. At this point every large index is known, hence the maximum is final. Before the leftmost large literal there is either the initial opening or a small literal of length ≤3U+6 with at most two intervening delimiters, since a positive formula has no empty clause. This proves the cost. For instance a long small prefix followed by one run of more than C large occurrences suffices for this test. Use R171b without early stopping on overflow. All comparisons, tokens and finite counters operate during the same scans, including the final one. The polynomial factors in C and U include all 36 rows, marker, both halts and widths. This improves a measured loss bound. It does not force the timely first wall.

## X172d · [PI-156](../../proofs/residue171.md) passes

Fix a protected scout and a single periodic coordinate prime r before considering controller choices. A selection depending on unavailable input, failure on a listed eligible row or excess dimension factor would invalidate this audit.

* Every pre-wall output position on a long listed word is occupied under the no-batch condition by [A167b](../A/cycle167.md). The scout only exposes an initial segment of the original emissions. All relevant coordinates fit A. On an off-list word verify the full periodic interpretation, use a prefix trie and require l≤min(M,v) via the capped maximum. No exact v beyond this test is needed.
* History before first arrival at L+1 is determined by the first L bits, including earlier work and physical observations. Start the selected controller before processing that scan. If some shorter off-list deadline ends first, the continuation cannot cause a loss by that deadline. A sum of class sizes suffices. The prime for this controller must remain fixed while PI-155 changes its dispatch prime.
* A low-dimensional cover after the specified deletions can be thinned before counting. The affine-flat and exceptional-column bounds count **original** coordinates. Repeated residue tests never add independent restrictions, even for repeated deleted coordinates. Constant columns add at most an empty mask. Sparse survivor sets shrink monotonically. The independent sparse poor-word dictionary with the original chosen rows and this rich-word controller would cover K simultaneously on the fixed scout. Therefore the deletion conclusion holds for every row choice on the same K. Removing redundant covering rows then gives distinct private words. The argument provides no uniform selector of K and leaves the other alternatives open.

**Control.** Python 3 checks the run count along all occurrence walks of at most eight crossings on up to five labels. Expected X172 7194.

```python
from itertools import product
checks=0
for length in range(1,6):
 for b in product((0,1),repeat=length):
  a=(0,)+b
  want=[sum(a[j-1]<a[j] for j in range(1,i+1)) for i in range(length+1)]
  def go(x,last,h,t):
   global checks
   assert h==want[last]
   checks+=1
   if t==0:return
   for y in (x-1,x+1):
    if 0<=y<=length:
     j=max(x,y)
     delta=(j>last and a[last]<a[j])-(j<last and a[j]<a[last])
     go(y,j,h+delta,t-1)
  go(0,0,0,8)
print('X172',checks)
```
