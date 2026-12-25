# D161 · Private assignments concentrated in one long prefix

Cycle 161, D for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), inclusive Q and any satisfying answer. Paper arguments. No novelty or separation assumption.

## D161a · Audit of [PI-152](../../proofs/resistant160.md)

I pass the argument. Each local test chosen on an easy word has an actual observation, prefix and descriptor set. Expanding to the common set only removes unlisted triggers. Every B word with the same maximum falsifying the answer has a distinguishing clause by construction. The common mask is sparse at completed clause boundaries since the descriptor set grows at most once per indexed descriptor on each word. On a B word preempted by a matching answer at an earlier live scan, the immediately printed suffix has enough time by monotonicity of elapsed time plus remaining output. The same holds on an old success on which an attempted replacement occurs. In either case the original row is still pending. Thus a lost success at a local trigger gives the specific violation of the empty inner search. A failed outer search instead gives a guard on every later proposed test, by using that very test as a witness if it has an empty inner search. Either conversion uses all k labelled copies. No negative query answer supplies an unconditional SAT conclusion. An uncovered B word, an unnoticed false local answer on B or a shared register of excessive size refutes this audit.

## D161b · Many hard words, each with many masks, in a common prefix

Under ordinary PB take valid e and unary k,M,S,L,D≥1. Put u=m+k+M+S+L+D+2 and g=c·bitlength(u), with c any fixed positive integer. Preallocate PI-152's joint state allowance P to be a sufficiently large fixed polynomial in u. Use a fixed polynomial common passive observation. In the resulting single polynomial horizon get a batch or PI-152's initial width or timing escape, or the following simultaneous outcome.

There is one sublist K of the actual resistant H, all words longer than L with the same first L bits. For **every** choice of a verifying answer per K word compatible with its first right scan, pad each chosen answer by zeros to M and use them as the candidate rows of [R120a](../R/cycle120.md) on K. Let W(F) count distinct survivor-restricted clause prefix masks on F (dictionary W before taking the union over words). Call F rich if W(F)>D.

* No g arbitrary length-M rows, even allowing truncation to the actual maximum, satisfy all rich words compatibly.
* More than g distinct rich words thus have a square identity matrix against some of the chosen padded answers, using the predicate “after truncation, verifies and extends the pre-scan emission”. In particular each of these words has at least D/(2M(k+1)) distinct clause descriptors. All retain PI-152's local resistance, for all compatible choices and tests, since they belong to H.

Taking D>L+1 permits counting at least D−L−1 distinct masks even after ignoring prefixes ending inside the L-bit common prefix. The words selected as rich may depend on the answers. The common K does not. Failure for some fixed c at every polynomial cap and horizon would refute this claim.

### Two independent observers

For any sublist on which all W(F)≤D, use the R120a sparse dictionary with the same full set of at most k rows. Its size is ≤1+kD, with ≤1+k² survivor sets. On any further sublist covered by g other rows use the full simultaneous masks of R120a for just those g rows, including the emission compatibility test. Two masks of g bits suffice for surviving answers and active clause union, with a prefix trie and counters. The product still costs a fixed polynomial P₀(u), since 4^g is polynomial. Both abstain on overflow or missing entries. A report from either is sound on every positive, including off-list words. Give either fixed priority on the first right scan. Thus any K resisting all P₀-state joint tests has the stated rich-word property for every assignment selection.

Delete redundant original padded candidates until the rich words are covered irredundantly. Each remaining candidate has a private word, yielding the identity submatrix. Each descriptor contributes at most 2M noninitial mask values per survivor set since only a first occurrence can add to the union inside a clause. At most k+1 different survivor sets occur on a single word, even under revisits. Accounting for the empty mask proves the descriptor bound.

### Localizing the joint obstruction

Partition the long words of H by their first L bits. If every class has a P₀-state joint test sound on positives through b, a **single** passive observer covers H. Use a trie over all short H words and the long prefixes. Track the highest visited position so far and current head position exactly through position L+1, honoring sentinel clipping. On a trie failure abstain forever. On a first right scan of a short matching word use its verified compatible suffix directly. Until that point its entire prehistory was determined by the matched bits.

On first scanning data at L+1, the whole deterministic observed history **before** that scan is determined by the L bits, no matter how many reversals took place. For each represented long class precompute the state its chosen controller reached after this history on a representative. The representative reaches this point by Q because all H words meet the timing requirement. Every longer-than-L input with this prefix has exactly the same history up to that point. Execute the first controller transition on the current data scan directly from its precomputed state. Continue in that controller thereafter. Nothing is simulated on any extra real step. This differs from [L154b](../L/cycle154.md) since e itself runs unchanged, and even the time of first crossing may exceed L+1.

The resulting P exceeds kP₀ plus fixed polynomial trie, position, suffix and control costs. It is chosen before b. Only one test per prefix is installed, never their product. Even with the 36 scans, all shifted halts and widened destinations the marked cap is polynomial in u. This contradicts PI-152, so some K is resistant. The singleton and empty cases are included. Construction from supplied tables, candidates and words costs polynomial time including their actual lengths. The argument chooses the resistant class existentially. No FP or T claim for finding that class is required. The R120a tests on supplied data have their ordinary guarded guarantees.

[X159b](../X/cycle159.md)'s supplied singleton F cannot give this obstruction. It has a one-row test with a=(1,0^s). Even local resistance alone fails for the permitted passive observation that keeps and freezes that answer's verification flag at the first right scan. Its first right scan is affordable with empty output, so G cannot match that frozen true flag and fail the proposed answer, even when no descriptors are requested. This uses an observation chosen for the family. It does not claim that every fixed observation defeats that example.

An exponentially large descriptor set or many private words on a supplied list is compatible with the [G122b](../G/cycle122.md) phenomenon. The next test is to exploit the universal quantifier over compatible answer selections in the **same** prefix, or to force a cheap productive return on one of those actual computation histories. No unrestricted implication follows.

### Control

Python 3 checks private representatives on finite masks only. Expected D161 41776.

```python
from itertools import product
n=0
for k in range(1,5):
 for masks in product(range(1,2**k),repeat=k):
  t=set(range(k))
  if any(not any(b>>i&1 for b in masks) for i in t): continue
  for i in tuple(t):
   if all(any(b>>j&1 for j in t-{i}) for b in masks): t.remove(i)
  assert all(any((b>>i&1) and not any(b>>j&1 for j in t-{i}) for b in masks) for i in t)
  n+=1
print("D161",n)
```
