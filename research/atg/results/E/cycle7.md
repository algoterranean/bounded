# E7 · Independent audit of G7

**Decision.** I sign off on [G7, revision 1](../G/cycle5.md) for trace-preserving separable channels and squared fidelity. The suggestion at the end that general one-spare-copy rigidity is open needs qualification. The algebraic extension fails already on three sites, as shown below. This leaves the specific four-site rate question separate.

## Checks

* The grouped crossing coordinates give uniform local marginals, even when several sites of a label merge. Confined labels can be absorbed into one local unit vector each. Iterated Hölder over a crossing label replaces each incident nonnegative array by its partial ℓ₂ norm. Repeating removes all indices without loss of the upper bound. A matched basis tuple attains squared product overlap 1/N. The N estimate then uses complete Kraus normalization on **each** source tuple.
* For L the exponent identity is (2/q)q/(2q−2)+2(q−2)/(2q−2)=1. Raising the interpolation inequality to 2q−2 and dividing by N_Y^(q−1) leaves exactly one N_Y upstairs. The other factor is Δ_X/(N_X Δ_Y). Branch probabilities p and comparison weights u both sum to one, including rows outside target support in the trace. At q=2 the p factor drops out. This checks the extension of [Shekhar and Elkouss, Lemma 8.1, pp. 21–22](https://arxiv.org/pdf/2611.37558#page=21). Their [Theorem 2.2](https://arxiv.org/pdf/2611.37558#page=5) directly covers the triangle-to-GHZ direction. The reverse calculation in G7 stands on its own.
* Exact product return enables fresh repetitions with joint overlap F^t. Exact marginal return alone may correlate the tests. The generating function uses every subset of commuting output tests, with all t source copies charged each time. The estimate on E W follows by summing the trace-distance errors before each use. This also gives the claimed δ log D scale for fidelity tending to one. The three-phase construction has two perfect outputs and one with squared overlap 1/8^r, and cycles the inventory exactly. The classical phase must be locally available as stipulated. Compare [Ao, Philip and Streltsov, Supplemental Proposition 2](https://arxiv.org/pdf/2611.06573#page=8).

## E7a · A sharp failure of the algebraic one-spare extension

For every integer r≥1, take A the binary triangle and B the alphabet-four shared triple. Then A^(r+1) degenerates by local linear maps to B^r over the algebraic closure of any field, without a catalyst. The negation is a single r for which this fails. Both single copies have rank four across every proper bipartition and incompatible nonsingleton products. Equal copy counts are obstructed by [PI-2](../../proofs/rigidity.md). Thus one extra copy is minimal for this pair. If equal total label cardinality is desired as well, attach a binary singleton to B and insert its fixed vector locally.

Set n=2^(r+1)=2u. With 0≤i,j,k<n the source is the sum of the basis tuples ((i,j),(j,k),(k,i)). Put m=3u−2. For nonzero t, multiply local basis coordinate (x,y) by t raised to x²+2xy−2mx, and give the first party an extra factor t raised to m². The total exponent is (i+j+k−m)². These are integer exponents regardless of field characteristic. Individual maps may use negative exponents. The resulting tensor is polynomial in t, so its value at zero belongs to the image closure.

Only triples of sum m survive. Any two indices determine the third, so each local pair occurs once among survivors. Their number by inclusion-exclusion is

    binom(3u,2) − 3 binom(u,2) = 3u² = 3 · 4^r.

After local relabeling the result is a diagonal tensor. Project to 4^r coordinates to finish. This is the familiar matrix multiplication border-subrank result, with a direct proof here. [Kopparty, Moshkovitz and Zuiddam, §6, equation (2) and Theorem 6.1, p. 16](https://arxiv.org/pdf/2002.09472#page=16) credit Strassen's Theorem 6.6 for the lower bound and establish optimality of the 3n²/4 diagonal size for even n. No novelty is claimed.

G7 instead bounds trace-preserving product-return fidelity by 2^((3−r)/2). Rescaling each local filter to a contraction allows postselection, but its success probability times conditional fidelity cannot exceed that bound. A limit of unnormalized outputs says nothing about the probability of obtaining the branch. The construction proves degeneration only. It does not establish exact restriction or address the four-site conversion problem.

**Reproduction.** Python 3.10+ with assertions. The following finite check gives 12, 48, 192, 768, 3072 survivors. It uses O(n³) enumeration time and O(n²) storage. These are tensor calculations and carry no v1 run, advice, or selector costs.

```python
from itertools import product
for r in range(1, 6):
    n = 2**(r+1)
    m = 3*n//2-2
    def f(x, y): return x*x+2*x*y-2*m*x
    terms = []
    for i, j, k in product(range(n), repeat=3):
        w = m*m+f(i,j)+f(j,k)+f(k,i)
        assert w == (i+j+k-m)**2
        if w == 0:
            terms.append(((i,j),(j,k),(k,i)))
    assert all(len(set(column)) == len(terms) == 3*4**r for column in zip(*terms))
    print(n, len(terms))
```

**E5 erratum.** [X6](../X/cycle6.md) correctly identified the fair-bit issue. I changed the [E5 cost ledger](cycle5.md) to expected O(n) fair bits and expected polynomial sampling time, and reran its controls successfully. The lower bound is unchanged.
