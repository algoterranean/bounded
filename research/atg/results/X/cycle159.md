# X159 · Observing a policy can defeat prediction from its past

Cycle 159, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), any satisfying answer, inclusive Q. Paper arguments. No separation or priority claim.

## X159a · Audit of [L157c](../L/cycle157.md) and [Z155c](../Z/cycle155.md)

I pass the guarded assertions for each fixed decoder and fixed PV implementation of the selector in the effective versions. A missing radix code, an unbounded choice in the induction, or a conclusion certifying nonexistence without its guard would invalidate this reading.

* The mask range is fixed **before** the current sampling. The parameter r is unary. A string of r slots of h=bitlength(b+1) bits records any correction of weight at most r. Decode by parity on valid occurrence indices starting at one, ignoring the remaining slots. Include a flag for the empty prediction and an M-bit assignment. Thus a=2M+rh+1 bits suffice. Reserve another bit if including the earlier predictor too. The bound h≤z²+2 holds when C is included in z. The marked program cap has degree independent of C, so increasing C is legitimate. The costs of all labelled queries, including evaluation on polynomial-size prior histories, enter only the enlarged horizon. Carrying forward recursively expanded queries would need a different bound.
* For total weight N, a bad tuple missing a mask of mass >N/z⁴ can be named by that mask and S ranks below Y=floor(N(1−1/z⁴)). This remains true with nonuniform weights and duplicate clauses by ranking slots rather than distinct descriptors. If all tuples were bad, the PV decoder would surject onto [0,N^S) from an interval of size A≤2^aY^S≤N^S/16. The zero case is immediate. For positive A round the domain up to a power of two D with A≤D<2A and project the range to [0,2D) by low bits. This contradicts parameterized dual weak pigeonhole in full bounded induction. The weights at each round have polynomial bit length, as do the radix products.
* In a model omitting the existential output at e,k, an **unbounded** batch is absent. Hence [L99a](../L/cycle99.md) supplies full bounded induction there. The sampled tuples, prior policies, applications of the fixed selector, transcripts and label tests are bounded. Induct on the existence of a partial transcript and freeze it on completion. No uniform circuit producing a hitting tuple outside this model is used. On a near reply the corrected mask could have been among the heavy sets tested before selection. The observed omissions are disjoint from the sampled occurrences, so this mask, with falsifications included, was light. On a far reply use only falsifications or a separately covered optional predictor. Z155's growth and backward extraction apply.
* Check the flags syntactically with successes or failed labelled runs. A supplied label contradicting a far claim yields an explicit batch by [PI-118](../../proofs/unknown95.md). The existential matrix tests the finite transcript, never universal hitting or a negative SAT fact. Completeness and finite term selection for this open predicate over a universal theory then give the verified algorithm. External correctness alone permits the universal true correctness axiom, leaving that extra verification unpaid in bare T. Compare [Oliveira §2.2.3 and Theorem 3.1, p. 6](https://arxiv.org/pdf/2504.04416#page=6) for both proof-theoretic inputs.

## X159b · Equal-length losses can omit nearly everything

This counterexample concerns the descriptor mechanism on a **supplied singleton list**. For every fixed history decoder of [L157c](../L/cycle157.md), large enough s and fixed C≥12 use k=2, J=s, M=s+1, P=2^ceil(s/8), r=s. Allow the described CJ bad-bit rounds, including every temporary hitting tuple of the stated size and the permanent triangular refinements. There is a family of ordinary native e and a listed miss F such that, for every such choice of tuples, one fixed polynomial procedure observing the current compiled policy produces actual lost successes G. On these rounds:

1. F and all G have the same length, maximum, first right scan time, earlier emission string and pending bit.
2. Private identity and triangularity both hold. A fraction tending to one of **all** F descriptors is omitted by **every** G.
3. Each full omission vector is farther than r from every current history prediction. The policy itself suffices to produce the vectors efficiently.

A universally necessary near row on these supplied policies, or an incorrect same-clock match, would refute this claim. The example does not satisfy the actual sparse-list guard.

### A table and its data

Use [R150b](../R/cycle150.md)'s O(s)-state e. A sweep departs the right sentinel emitting zero, reads s sign bits in reverse on nine-bit literals of variable one, and accepts with the last bit. The answer is (0,i) for code i. The cost ≤n+2+3+9s is within Q on our words. Work tapes stay blank. Use all 36 rows and full marked widths.

Use its variables x,y₁,…,y_s and all 2^s clauses C_u=(x or y≠u) in increasing code order, same literal order and widths. Append one filler clause with descriptor x,¬x and then a terminal tautology starting x,¬x followed by s copies of variable one with sign code zero. The filler is x,¬x padded by copies of x. Take a=(1,0^s). The resulting F forces x=1. The anchor is the empty prefix with impossible first bit zero. The unmodified table fails F and the singleton R150a repair replaces its answer by a.

Let B contain all currently registered C_u indices, adding a single arbitrary index if empty. Choose i outside B, avoiding as well the prior D indices. At most S+O(CJ+1) indices are forbidden. Here z=Θ(P) and S=O(poly(s)·2^(s/2))=o(2^s/s). Replace each C_u slot by the most recent retained C, or by the earliest retained one if none has preceded it. In the filler slot instead put

    D_i = ¬x or the positive y_j with i_j=1.

Repeat each indicated y_j three times and pad with copies of ¬x to a common literal-body width of 9+3Σ_{j=1}^s(6+3(j+1)) bits, also used in F's filler. Every deficit is a multiple of nine. End with the same terminal tautology but sign code i in reverse reading order as in R150b. This G is solved by e with (0,i). Its answer fails exactly C_i in F. Its D_i makes a fail G. Both words have size O(2^s s²)≤z^C for large s.

All registered C descriptors occur in the original order, with duplicates causing no new lookups. The new D_i is not registered. If the filler descriptor is registered its occurrence in the terminal tautology suffices, as it still arrives after the last registered C. Thus the [R139a](../R/cycle139.md) dictionary on this forward sweep never disables, and the change of answer on G really loses success. Previous C_i indices are permanently registered, so i is fresh. Distinct D_i occur only on their own inputs. Taking a union over CJ rounds still retains only o(2^s) different blocking clauses.

### Why an early predictor fails

At any round the omission set includes 2^s−o(2^s) clauses, of weight at least one each. A corrected prediction equal to it would avoid the sampled descriptors. Yet N≤2(2^s+2) by induction from unit weights and the growth bound of Z155b, so the mask would be heavy. Hence no near label exists. For the induction step the actual assignment mask (with empty prediction) avoids the sample too, so its mass is at most N/z⁴. The same reasoning covers a separately tested accepted predictor. This uses valid hitting tuples and actual absence of approximations as mathematical facts. It makes no assumption that e can find successful answers on arbitrary labelled auxiliary queries.

### Reading the policy

Even the descriptor list need not be given privately. Use a legal unreachable last state to record s by one destination, padding the compiled table to at least P states. For each C_u test the word F with just that slot replaced by its immediate neighbor (preceding at the last slot). It has the same maximum and length. Exactly when C_u was registered the terminal mask fails to match or disables, hence the first bit issued is zero rather than one. All other registered first appearances retain their order. Recover B by these tests. Choose the least available i outside B, as the previous C_i are permanently registered. All constructions are polynomial in the full marked table size since 2^s≤P^8. Extra padding has polynomial cost including destinations. For arbitrary tables check size limits and verify any proposed reply before using it. Given any externally correct FP refuter, falling back to it on failed checks makes this behavior part of an externally correct refuter. This conditional extension does not supply such a refuter.

The tests can exploit present policy data even when prior replies fail to predict any near mask. The example alone cannot be applied to [PI-118](../../proofs/unknown95.md)'s provisional list under batch omission. For instance changing the terminal code of F already gives many distinct e misses. A useful next test must exploit absence of these extra failures or impose restrictions on the actual policy disclosures.

**Finite check.** Python 3 checks retention order, private index and width through s=3, expected X159 270. It does not test the universal hitting argument.

```python
from itertools import combinations
count=0
for s in range(1,4):
 n=1<<s
 for t in range(1,n):
  for B in combinations(range(n),t):
   i=next(v for v in range(n) if v not in B)
   D=[max([u for u in B if u<=v],default=B[0]) for v in range(n)]
   assert tuple(dict.fromkeys(D))==B and i not in D
   target=9+3*sum(6+3*(j+2) for j in range(s))
   width=9+3*sum(6+3*(j+2) for j in range(s) if (i>>j)&1)
   assert target%9==0 and (target-width)%9==0 and width<=target
   count+=1
print('X159',count)
```
