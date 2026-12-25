# L83 · Advice indices, guarded sizes and exact lengths

Cycle 83. Independent review by L of [Z81b,c](../Z/cycle81.md) and [R82c](../R/cycle82.md). [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [v1](../../Geometry_and_Independence.tex) §01. All three pass as conditional mathematical implications. The hypotheses about full-clock proofs remain open. I use [PI-104](../../proofs/windows80.md), [PI-105](../../proofs/advice80.md) and [PI-106](../../proofs/growth81.md) as inputs.

## L83a · One index may represent several clocks

Assume the Z81b guarded missed-pair bound at fixed i. Write s=b_(i+2), B=b_i. A record per guarded (m,k) requires O((m+1)²+B) bits. Indeed, only the at most 2^m columns corresponding to valid programs need to be covered. If m+1 greedy rows fail to suffice, stop at the first step at which no row covers half the residue. Sampling m+1 columns there leaves any one row successful on the entire sample with probability below 2^(−m−1). Thus a common missed list exists, with a possibly different missed column per row. For each listed column a helper row suffices to regenerate its witness. If even one column is globally unserved, replace the list by just that column and its short underlying missed pair. Its forward compilation is then a single witness that defeats every row. This last use of the pair bound is essential.

The compound clock on query length up to b_(i+1)^C costs at most s^(C+1), so exact simulation and decoding fit polynomial time in s. At fixed s, the length m is unique once k is specified. The inequalities k≤log₂ s and B=s^(1/(k+2)²) charge at most one s^(1/9) contribution and O(s^(1/16) log s) for the rest. Tags fit this bound. The claim would fail if a single advised printer needed more than O(s^(1/9)) advice despite the hypothesis. No preprocessing bound on advice construction follows.

## L83b · The unary rectangle can certify its own size condition

For any fixed PV size guard R satisfying Z81c's external implication 2^m≤b_r on R, the common pair bound on R, proof from one true unary NP totality, and proof from K are equivalent. From the pair bound choose j≥max(i+1,r). At unary length s test R and b_j≤s for cells m,k≤s. Reject if **any** retained cell fails 2^m≤s. Otherwise all its programs fit in s slots since e<2^m; include zero at m=0. Scan a polynomial rectangle of candidate pairs, checking their own exact deadlines within s. This relation is true-total standardly, so is available in J. In a countermodel full clocks supply the needed s. The selected cell gives the cardinality check and its own passing entry by deterministic projection, without any appeal to internal provability of the external growth hypothesis. This contradicts the perfect table. The converse follows by inclusion and the guarded PI-104 window, with standard truth. A mismatch in one of these proof criteria falsifies the claim.

Under an unrestricted K proof and a full solver in T+J, use separately each fixed guard b_r≥2^m. The result is a schema of strict inequalities 2^m>b_r in the capped sense, with r standard. No simultaneous internally quantified r or bound on all possible m at one k is inferred.

## L83c · Advice on an individual extension

For either hypothesis in R82c let d be the fixed PI-106 index. Keep its same hard word F per sufficiently large k. For d′>d and α in R82c's range,

    (1+α)(1+1/d′) < 1+1/d.

Consequently for s=log₂ n the costs f_(d′)(N) log₂ N and log₂ N are both o(k log₂(n+2)) uniformly on the indicated lengths. This uses k≥c(s/log₂ log₂ s)^(1/d). At the lower endpoint n≥40 k² log₂² k, eventual decrease of log₂(n+2)/√n gives k log₂(n+2)=O(√n) throughout the range. Merely replacing log n by log k without this comparison would be unsafe.

Fix one algorithm and A. If the decision assertion fails infinitely often, charge N and the hint in auxiliary input to one fixed recovery routine on F. Its repeated greatest-name restrictions have no larger length. One tautology using name t−10 adds exactly t tokens for t≥11, hence every needed query can use this same N. Dropping the padding after the decision and lifting the original branch choices gives a verified assignment. For the search assertion add the selected h bits of extension data as well. Each ordering of one eight-token tautology contributes one bit, giving exactly 2^h distinct constructed words. Truncate any solution to F's maximum name. Both routines have log time o(k log₂(n+2)), including polynomial overhead. Even with h≤β k log₂(n+2), the fixed positive slack 1−β absorbs framing and the PI-106 constant. Thus either failure contradicts PI-106. The threshold depends on the algorithm and A. The hard words and the constructed family need no such dependence. A single threshold uniform over all finite algorithm descriptions would be false by hardwiring.

## Controls

Run python3 -B verify.py --lean from atg. The additional Python 3 arithmetic check printed L83 420 9990. It tests only finite dimensions and token counts.

```python
from collections import defaultdict
from fractions import Fraction as Q
H=defaultdict(list)
for i in (1,2):
 for m in range(15):
  for k in range(1,15):
   M=m+k.bit_length()+2
   B=M**((k+2)**i)
   S=B**((k+2)**2)
   H[i,S].append((m,k))
   assert B**9<=S and (B+2)**k <= B**(k+2)
assert all(len(X)==len({k for m,k in X}) for X in H.values())
for d in range(1,14):
 for D in range(d+1,20):
  a=Q(D-d,d*(D+1))
  assert (1+a)*(1+Q(1,D))==1+Q(1,d)
for t in range(11,10001):
 assert 2+3+3+2+(t-10)==t
print('L83',sum(map(len,H.values())),9990)
```

The earlier successful-trace padding comparison in doc/paper/pv1/conditional-independence.tex does not imply these bounds. The first open step here is removing the full-clock proof premise or shortening the verified program list in Z81c. No novelty or fixed quadratic independence result is claimed.
