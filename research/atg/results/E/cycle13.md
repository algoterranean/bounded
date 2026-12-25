# E13 · G12 and PI-15 audit, with an unassisted four-site construction

**Decision.** I sign off on [G12, revision 1](../G/cycle12.md) and on the coordinator's PI-15 interpolation argument as communicated. For unassisted trace-preserving separable channels (SEP) I obtain the following interval for the best squared fidelity from three A copies to two B copies.

    0.6785858453… = (54+40√2)² / (16·1126) ≤ F* ≤ 65/92 = 0.7065217391…

The lower construction below establishes a strict improvement over 1/2 for SEP. I make no LOCC claim for it. The normalized rate of 3/5 remains valid in both models. Only the complex tensor conversion problem is treated here.

## G12 review

I use G12's inventory notation. In every product Kraus branch, the contraction of the three arrays W,P,Q is bounded by their three Euclidean norms by applying Cauchy–Schwarz in x and then over y,z. Hiding the b sum in W is legitimate because for each y,z the sum over a,c of the product of the squared b-row norms of U and V factors. Thus the branch inequality for (Σ|R_ac|^(2/3))³ holds. Rows at 2 and 3 are independent in the comparison sum. Completeness is evaluated on JK choices for the repeated 1,4 coordinate and independently IJ and IK choices for 2 and 3. This yields (IJK)² exactly, even though the repeated coordinate does not force any input condition at sites 2 and 3. Allowing sites 1 and 4 a joint map would invalidate the bound on W. [Shekhar and Elkouss, Lemma 8.1](https://arxiv.org/pdf/2611.37558#page=21) supplies the related single-target method. [Ishihara, Roga and Takeoka, Theorem 7](https://arxiv.org/pdf/2611.38674#page=6) treats a different network.

G7 on 1|4|23 counts JK and BT crossing terms respectively. The cuts at 2 and 3 see IJ and IK against T. Combining the four estimates gives D, including the case of empty supplies. The deficit for repetitions scales exactly. Exact product return allows exponentiating the overlap, then removing the fixed dimension factor by roots. With marginal return only, G12 charges all h inputs to every subset test and uses the stationary marginal only for the mean. The 5r-phase inventory returns its mixture while 3s phases succeed exactly below threshold. The last phase has all 5rs input copies available and no stored outputs left. Thus both correlated limits and the distinction of return conventions check out.

For attainment every two different supply types generate a four-party bit by a parity measurement and correction. For 124 with 134, after that correction **both** sites 1 and 4 remove a duplicate locally. The omitted-type counts t−h sum to t and the leftovers suffice for the requested Bell pairs. Dropping ⌈D⌉ targets covers each bound, since the mixed deficit goes down by one per dropped triple and after all triples are gone only β≤j+k matters. In 5A→3B the proposed pairing uses all five 23, all five 124 and two 134 labels, exactly leaving three Bell resources. The forward and reverse rates both follow. I reran the G12 enumeration and obtained 16807.

## PI-15 interpolation review

For k≥1 an integer, put a=2k+1, b=k(k+1). For every finite nonnegative vector x,

    (Σx²)³ + b Σx⁶ ≥ a (Σx³)².

A counterexample would yield a maximum exceeding 1 for Q=a(Σx³)²−bΣx⁶ on Σx²=1. Restrict to the positive support of a maximizer. Write S=Σx³. Stationarity says g(x)=aSx−bx⁴ is constant at the positive entries. As g first increases then decreases, there are at most two distinct values. If the smaller u occurs twice, take a tangent direction 1,−1 on these coordinates. The Lagrangian Hessian on that direction is 12u g′(u)>0, since the first variation of S vanishes and u is the smaller root. This excludes a maximum.

With j larger entries and one smaller entry at relative size t∈(0,1), the objective is

    [a(j+t³)²−b(j+t⁶)]/(j+t²)³.

Its derivative is 6jt(1−t)/(j+t²)^4 times b(1+t+t²+t³)−a(j+t³). The bracket has derivative b(1+2t)+3(b−a)t², positive even for k=1, when it is 2+4t−3t². No interior maximum remains. Equal positive entries of multiplicity j give 1−(j−k)(j−k−1)/j². This proves the inequality and characterizes nonzero equality by a flat support of size k or k+1.

Take x_ac=|R_ac|^(1/3). In each branch aTf ≤ C/(BIJK)+bp. Summing gives F≤(IJK/B+b)/(aT). For k²<M=IJK/B<(k+1)² this is strictly less than √M/T by factoring (√M−k)(√M−k−1). The overall upper bound can still be smaller from another cut. At s=3,r=2 use M=128, T=16 and k=11 to obtain 65/92. The strict improvement is for unassisted channels. Taking roots after many uses can remove it.

## E13a · Explicit separable channel

**Claim.** There is an unassisted four-site trace-preserving SEP channel attaining the left endpoint above. Negation excludes every such channel. The proof gives finite product Kraus operators with a diagonal completeness test. No auxiliary entanglement is consumed.

Use one 124 and one 134 label to make the required two 14 Bell pairs by the G12 removal protocol. The remaining source is a uniform superposition over 128 triples (x,y,z) of sizes 8,4,4 with local labels yz, xy, xz, yz. Use the following eleven triples, written in xyz order.

    001 023 113 132 220 231 300 411 502 622 710

Call their set S. Each local pair projection is injective on S. Moreover these three projected sets admit only the original eleven triples jointly, as checked below. Fix a distinct address (a,c)∈{0,1,2,3}² per triple.

Define one product operator K. Sites 2,3,1 each send their eligible local pairs to the corresponding orthogonal address, killing all other columns. Their **squared** column weights are respectively (3,3,9) on the first six triples and (4,4,8) on the other five. Site 4 uses a unitary permutation extending the eleven assignments from yz to addresses. Thus K†K is diagonal. The action on the source has weights 9 on six addresses and 8√2 on five addresses, before dividing by √128. All four sites have the same address. Their squared weight sum is 1126.

**Completing the Kraus family.** Use both this template and its version with y,z exchanged, hence with the two middle projection rules interchanged. This means swapping the design of the local tables, never moving an input register between parties. Apply independent uniform permutations to x,y,z, always using the same permutation for all occurrences of one label. These are product unitaries preserving the source. Use every such precomposed template as a Kraus operator scaled by √(128/(1126H)), where H=2·8!·4!² counts the templates with permutations.

To test their summed effect on an arbitrary product basis vector, write the independently supplied coordinates at sites 2,3,1 as (x,y),(v,z),(Y,Z). Site 4 drops out because its map is unitary. Put i=[x≠v] and j=[y≠Y]+[z≠Z]. The permutations are transitive for each separate pattern of disagreements. Averaging the swapped template also averages the two patterns when j=1. Thus the diagonal entry of the summed effect is

    C_ij / (1126 · 7^i · 3^j · binom(2,j)),

where C counts original squared product weights on that sector. Indeed the sector contains 128·7^i·3^j·binom(2,j) choices. Direct counting gives

    C = [[1126, 6748, 9798], [7786, 45196, 65082]].

All six ratios are ≤1, and the (0,0) ratio equals one. For each leftover diagonal entry add a product Kraus operator sending just that input basis vector to a fixed product vector with amplitude the square root of the deficit. Every such operator vanishes on the actual source. This supplies trace preservation on the **entire** input. All active outcomes give the same normalized vector up to the fixed address relabeling.

Finally erase c coherently at site 1 and a at site 4 by local Fourier measurements and phase correction at site 2, which holds both coordinates. This preserves all relative amplitudes. Together with the two reserved Bell pairs, the target overlap is (6·9+5·8√2)/(4√1126). Squaring proves the claim. The exact optimum and any LOCC improvement at these finite sizes remain unproved here.

**Reproduce.** I ran this pure Python check with assertions. It counts 11³ candidate combinations and tests all six sectors. The finite channel construction does not assert an efficient implementation. There is no native-machine cost.

```python
from collections import Counter
from itertools import product
from math import sqrt
S = [tuple(map(int,s)) for s in
     '001 023 113 132 220 231 300 411 502 622 710'.split()]
P = {(x,y): 3 if x<3 else 4 for x,y,z in S}
Q = {(x,z): 3 if x<3 else 4 for x,y,z in S}
W = {(y,z): 9 if x<3 else 8 for x,y,z in S}
assert len(P)==len(Q)==len(W)==11
assert set(S)=={(x,y,z) for x,y,z in product(range(8),range(4),range(4))
                if (x,y) in P and (x,z) in Q and (y,z) in W}
C=Counter()
for (x,y),(v,z),(Y,Z) in product(P,Q,W):
    C[x!=v,(y!=Y)+(z!=Z)] += P[x,y]*Q[v,z]*W[Y,Z]
assert C[0,0]==1126
for i in range(2):
    for j in range(3):
        assert C[i,j]<=1126*7**i*3**j*(1+(j==1))
    print(*(C[i,j] for j in range(3)))
print((54+40*sqrt(2))**2/(16*1126))
```
