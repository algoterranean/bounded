# Z184 · Recover the repair policy from a sparse record

Cycle 184, Z for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), ordinary [v1](cycle32.md), any satisfying assignment by the inclusive square. Paper arguments. No novelty or separation assumption.

## Z184a · Independent audit of R178a, A181b and D180a

Independently verified mathematical result. I pass the three proofs with the incoming credit test and the following checks. A late passing word, unsupported trigger or loss at a final permitted emission would refute this review.

* At every positive first visit the immediately preceding movement was right from the running maximum. The clipped counter in [A181b](../A/cycle181.md) is then zero **before** that movement. After a visit at or above y, while the head stays above y−W−1, clipping cannot lower the counter below y minus current position. This proves the repeated-site bound. The counter must ignore payment moves. The physical suffix machine includes them.
* For [R178a](../R/cycle178.md), when the wall test passes a surviving matching key was enabled through the first visit to the true cut. At that visit every older target is strictly nearer. The trie includes the true remaining suffix after any farther renewal. The only movements charged outside logical actions are actual payments. No pooling across tables occurs. At the cut the constant 45 plus the tag length contribution and the multiple-of-three increment keep the cut aligned. The old-success obstruction allows the paid visit to be a revisit.
* In [D180a](../D/cycle180.md) repeated visits do not change the distinct positive-name count. A positive head also in its own body only fires when already true. Every new derivation under a feasible backdoor assignment is forced, so p passes and the final test suffice. An input lacking p+1 as a used name still allows either bit there if the maximum is larger. If smaller, any excess prior emission gives the usual opposing extension. The head used for arithmetic never needs a test of its hidden origin. The initialization, excursions, return scans, output and halt fit the stated reserve.

## Z184b · Different backdoors and different tail answers at one wall

Conditional theorem. Assume PB. Use the enlarged [A181b](../A/cycle181.md) scout with [D180a](../D/cycle180.md)'s reserve and g=a·bitlength(u), a fixed. Fix any constant d≥1. In one polynomial horizon obtain a batch, a scout obstruction, or **absence** of the following certificate on the long provisional list. Existence of such a certificate despite neither alternative at any polynomial cap would refute the result.

Choose one truth convention on names through p and one partial pinning of residues modulo q, excluding (p+1) mod q. For each long F choose **its own** X_F⊆[p] of size ≤g and its own completion y_F of the pins. Require the following.

1. Every all-small clause has at most one distinct positive name outside X_F in that convention.
2. Every other clause has a literal on a name above p true under the pins, or projects to at most d distinct signed unpinned eligible residues with at least one true under y_F. Projection discards small literals, all pinned residues and the excluded residue.

Pinning all eligible residues recovers the common tail case. For any fixed convention there need be no single common backdoor. For example, on two disjoint sets of g+1 names use one positive clause on the first set on one word and one on the other set on a second word. Each needs g deletions, and their union needs 2g. Opposite units on the same eligible tail name on the two words can simultaneously defeat a common tail. This tests fixed policies on supplied words only.

**Proof.** On the physical walk use [R120a](../R/cycle120.md)'s complete forward events. Per active clause track the set of distinct positive small names in a dictionary containing all subsets of X_F union {i} over all F and i≤p, and a local overflow state. Its size is ≤1+kp·2^(g+1). In parallel record presence of a large name, pinned truth and the projected set with overflow after d distinct signed residues. The latter needs at most (2q+1)^(d+1) states. Wait until a complete forward close before acting. A mixed clause may overflow the small dictionary and later see a pinned hit. An abandoned traversal commits nothing.

At completion of an all-small clause accumulate all unordered edges joining different positive names. On a mixed clause without a pinned hit accumulate its projected clause as one item. Reject service on relevant overflow only. Both global records grow by union. Keep the joint masks occurring at clause boundaries on the long list, at most

    1 + k (p² + (2q+1)^(d+1)).

Repeated literal events and completed clauses are idempotent. First complete crossings are ordered. Thus a listed path never needs a missing lookup, while a missing lookup elsewhere disables service. A final signature matching a listed final signature supplies that representative's X and y. The X covers every accumulated edge, precisely the condition on positive names. The y satisfies every recorded projection. This works even on unseen words whose full clauses differ. Every such passing positive allows the solver to replace both tapes without needing a fallback, by Z184a. Require the uniform gate and emitted length check. On abstention preserve the scout. The [D94a](../D/cycle94.md) short patch outside this table is compatible by the pre-wall argument or gives the batch.

The signature and the index of its representative are finite registers. Only one representative is run. Recompute all-small clauses and use the unchanged charged scans of D180a. No native search over candidate policies is needed. Include all polynomial register products, 36 rows, widths, shifts and marker. Choose b absorbing the marked cap with only bitlength dependence on b, then construct the provisional list. Table construction also charges all input and trace data. On the protected branch without a batch the table solves every positive through b, contradicting PB by [PI-118](../../proofs/unknown95.md).

## Z184c · A single query for the joint certificate

Conditional theorem. With an FP first selector of fixed polynomial bound one can produce a batch, a scout obstruction or a failed family of k labelled runs on the joint certificate question. **Every** valid certificate for the returned list converts this last output to a batch. The procedure needs no policy supplied in advance. With a T=PV₁ verified selector these open checks and conversion have a T proof. A certificate unable to fill the returned failed runs or a use of an unverified negative search inside T would refute this claim.

Use [Z170d](cycle170.md)'s guarded scout selection, with the A181b flag and explicit credit vectors. On reaching a guarded protected scout ask e once on k labelled versions of the [PI-89](../../proofs/induction65.md) encoding of the open certificate test, with explicit lists, pins and per-word choices. If all fail keep the records. A supplied certificate lifts to every version. Otherwise decode one and apply the first selector once to the repaired table. A reply through b must violate the outside-list guard, an old-success preservation guard or a checked timing or prefix condition supplying extensions. Each gives a batch. All labelled computations use e itself and a single polynomial enlargement.

For internal verification use the term's syntactic size bound in choosing b. In S¹₂(PV) check the prefix invariants by length induction on the explicit scans. For Horn closure compare each forced bit to the supplied positive assignment in its own backdoor trial. A changing pass increases the bit count, while a stationary feasible trial passes verification. For the two sparse records compare each lookup to the directly recomputed sets, using an explicit earliest failed event. All powers 2^g have polynomial value. The universal open checks with arbitrary candidate replies and certificates descend by the conservation used in PI-89. Apply the selector proof only to the validated table. In a model omitting Batch at e,k the failed family therefore excludes every represented certificate. Externally correct FP suffices externally. Bare PB supplies existence. No unguarded proof of certificate absence follows from the failed runs alone.

[Corollary 2 of Lokshtanov et al.](https://arxiv.org/pdf/1203.0833#page=27) treats detection of renamable Horn deletion backdoors. Here the cost concerns recognizing enough about the current input during the original computation. Parent tensor notes §§84 and 298 and Paper 5 concern different conservation, proof syntax and clocks. No replay at a nonstandard degree is used. Next remove the shared polarity condition or compress unbounded tail projections. Both independence goals remain open.

**Control.** Python 3 exhausts graph signatures of two clauses on four names. Expected Z184 4096.

```python
from itertools import combinations
count=0
for a in range(16):
 for b in range(16):
  clauses=[{i for i in range(4) if m>>i&1} for m in (a,b)]
  edges={e for c in clauses for e in combinations(sorted(c),2)}
  for x in range(16):
   X={i for i in range(4) if x>>i&1}
   assert all(len(c-X)<=1 for c in clauses)==all(set(e)&X for e in edges)
   count+=1
print("Z184",count)
```
