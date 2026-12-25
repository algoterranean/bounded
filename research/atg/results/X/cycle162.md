# X162 · Joint audit of active repair and prefix concentration

Cycle 162 for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), marked [v1](../Z/cycle32.md), inclusive Q. Paper arguments with no priority or separation claim.

## X162a · Audit of [PI-153](../../proofs/intercept161.md)

I pass under its fully funded hold, preselected active policy and [X160c](cycle160.md) recommendation interface. A premature decision with insufficient output time, a missing original scan in a committed block, or a false off-list replacement without a guarded violation would refute this audit.

* Keep the [PI-151](../../proofs/escrow156.md) choices and mask dictionary separate. In the other dictionary one falsified clause distinguishes each retained incompatible answer on every B word of the same width. Additional descriptors restrict off-list activation and preserve every target match. A trigger at the first scan must include the current pending action without executing it. Later simulated recommendations see precisely the logical emitted prefix, even if its last bits have never reached the output.
* With d withheld bits at entry and h additional logical bits before an intercepted row at offset j, d+h≤g+j. For remaining length r≥0, max(1,r)≤g+j+max(1,r−d−h). Thus immediate replacement from the physical prefix at block entry costs at most a logically timely completion. Every needed future scan in that block is fixed before committing. The last work move needs no scan of its destination. A rejected block advances no observer until recovery finishes. Return and flush use their maximum time, and zero-cost release starts the original scan immediately.
* On listed words with scheduled logical coverage an earlier trigger is timely by monotonicity of logical time plus minimum remaining output. Even an earlier boundary decision replacing all held bits satisfies this inequality since the balance covers them. For scheduled **physical** coverage after many gains, the logical time may already exceed Q. An earlier retained alternative then has the same physical prefix and no later start. It is immaterial that a later logical consultation could lack an on-time promise. An old success cannot run past Q and cannot encounter a certified doom. Any loss of such a success must therefore violate the proposed recommendation guarantee or a chosen local test. The original guards apply.

## X162b · Audit of [D161b](../D/cycle161.md) on that same H

I pass the simultaneous conclusion. A missing sparse mask, a timing mismatch at a prefix boundary or a private-word count below the bound would refute the audit.

Choose the prefix class budget P₀ first. It covers the sparse [R120a](../R/cycle120.md) implementation on poor words with **all** chosen rows, together with an independent small full-mask observer on rich words. Revisiting any clause replaces its old survivor set by a subset, and the only accumulator required is its intersection with an original listed prefix mask. The original prefix dictionary counts the empty mask. At most 2M new masks per distinct descriptor and survivor set and at most k+1 such sets per word give W(F)≤1+2M(k+1)·count. Richness therefore suffices even at integer equality in the claimed descriptor bound.

Choose P large enough for the outer trie and all class controllers, then b covering PB for PI-153 at this enlarged cap. On a matched long prefix the recorded controller state must be the state *before* reading position L+1 for the first time. The entire earlier e computation is determined by that prefix, including work scans, positions, reversals and emitted bits. This conclusion holds also for off-list inputs, even if their own deadlines precede the first such visit. Process the new scan directly. At a short exact terminal the offered suffix is already compatible. If all classes had first-scan tests, their union would meet even PI-153's recommendation interface. Thus some class K resists P₀ on the same H. P need not be available on K. The irredundant cover yields private rich words because each indispensable row has a word missed by all the others after truncation and prefix testing. K is fixed before choosing these rows. The private words and the identity matrix may depend on them.

## X162c · Disjoint actual losses across the private words

As an immediate conditional consequence under PB take unary J≥1, S≥kJ+k in D161b, before fixing any horizon. Retain PI-153 and D161b's batch and initial escape alternatives. Otherwise for every choice of the rich identity family above, all its private words can each have J partners, **globally distinct** across all the words. Each partner is an actual e success through b, matching the width, first-scan emitted prefix and prescribed observation at the matched scan. Its anchor's private answer fails it, and every other selected private answer fails verification after truncation or disagrees with that prefix. Include a first-right-scan flag in the common observation before the construction if the matched scan too must be first. Failure for some such family would contradict the local response guarantee of [PI-152](../../proofs/resistant160.md).

For each anchor F keep the first scan and its own private compatible answer a. For each rival selected row compatible with the prefix, its truncation fails F by privacy. Require presence of a descriptor witnessing that failure. This uses fewer than k tests. Visit the anchors in order, choosing all J partners of one before advancing. For each previously selected G of the same width failing a, require absence of a descriptor of one G clause false on a. Such a descriptor is absent on F. Fewer than kJ tests suffice. A previous G satisfying a is excluded already by local resistance, and another width cannot match. The new partner therefore exists and is fresh. Within one anchor the false descriptors chosen from its own partners are present on their diagonals and absent in later partners, giving a triangular presence matrix.

This last extraction uses polynomially many scans and response calls on supplied witnesses. It changes no native transitions. The underlying observers and fixed products still count all 36 rows, state widths, marker and shifted halts. PB alone is existential. With a first selector use the local guarded procedure on supplied families, retaining the batch return at each step. No effective selection of K is inferred. The additional partners are successes. The unresolved task is to force further misses in this same horizon, for instance by solving the compatible alternatives on the private words without harming the partners.

**Control.** Python 3 checks the interception inequality, including zero remaining length. Expected X162 69300.

```python
checks=0
for v in range(9):
 for w in range(v+1):
  for g in range(10):
   for d in range(g+1):
    for j in range(7):
     for h in range(j+1):
      assert max(1,v-w)<=g+j+max(1,v-w-d-h)
      checks+=1
print("X162",checks)
```
