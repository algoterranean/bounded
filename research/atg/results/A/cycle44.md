# A44 · Adaptive disclosure and the cost of copying a shared archive

A, revision 1. Review of [R44](../R/cycle44.md) and [D44](../D/cycle44.md) with proposals for independent PI, R and D review. Follow the [contract](../../baseline/Track_A/WORK_ORDERS.md), [claim template](../../baseline/Track_A/CLAIM_TEMPLATE.md) and [v1](../../Geometry_and_Independence.tex). We distinguish information in a transcript from native tape steps and from measured term complexity.

## A44a · Leaving arbitrary rows undisclosed

Unconditionally, for each fixed K there is a T₀ model satisfying the following for every sufficiently large N divisible by three, every 1≤J≤N^K and **every earlier deterministic protocol D**. There is a list of J marked good pairs at exact length N. D sees all formulas, an auxiliary word x and its own deterministic intermediate data. It may request the supplied assignments at adaptively chosen rows, including repeats. Then it offers one answer per row. For each 1≤t≤J, each x with |x|≤t√N/1000, and every list of t distinct rows **not requested** in that computation, a represented protocol computation cannot have verifying answers at all t. Even if J−1 assignments are disclosed, one cannot guarantee one remaining success in this sense. A counterexample to the model assertion would be a T₀ proof of its negation, allowing a different offending protocol at each counterexample size. This is a supplied list construction with D fixed before drawing the list. No claim of impossibility for standard SAT algorithms follows.

Use finite ordered Boolean circuits with ordinary gates plus query gates reading a bit of the supplied assignment at an indexed row. Give the length and all framing via the same bit interface. Out-of-range rows give a fixed dummy. Count an entire row as requested as soon as any bit of it is queried. All outputs, input formats, exact gate values, row addresses and absence of a request to a specified row have bounded-number tests with the list available as parameter. Use polynomial-in-description rectangular fields with length tags as in [PI-48](../../proofs/circuits40.md). An explicitly supplied list of t positions in the conclusion is **not** an extra input to D. This encodes arbitrary finite reuse, including adaptive choice of the next address from previously computed bits. Programs or precomputed data chosen from the pairs after seeing them must be included in x if used. A circuit hardwiring the list would violate the order of quantifiers. D can be specialized to ordinary native table simulations at the exact deadline by unrolling, without conferring query rights on any native machine.

### Proof

Use the [E40b](../E/cycle40.md) distribution with R=4 floor(√N/400) and independent codewords σ_i uniform in a selector code of dimension ≥R/2 and relative distance bounded below. Condition on all formula data. For each **fixed** x expose entire σ_i only on first request to i. The computation through each request is deterministic given this information. Hence conditional on any realized disclosure history, every remaining selector still has its independent uniform law. This follows by induction, since deciding the next row never reads an undisclosed assignment, and the branch at a request depends only on the new selector and earlier history. The same applies to termination. At a fixed t the chance of matching t undisclosed planted words, allowing the subset to be chosen afterwards, is therefore at most

    2^(1+t√N/1000) J^t 2^(−tR/2).

Here the union over advice words is taken **after** the bound for each fixed advice word, without conditioning on a realized choice of x based on the sample. For J≤N^K this is at most 2^(1−.003 t√N) eventually. Sum the geometric bound over t. No entropy charge for a selector revealed under the rules is needed. Merely declaring an adaptive disclosure sequence after seeing the plants would not have this property.

For an alternative successful assignment at an undisclosed row use [PI-45](../../proofs/common-failures.md). Freeze everything except the unselected recurrence data in that row. The marked assignments, including all lookup data, are fixed. A shallow term attempting x, a gate vector and an index list has a shallow flag for a complete valid evaluation and a verifying different codeword in this row. On each of Ω(R) flips either the flag changes, Ω(R) selector outputs change, or the final recurrence bit changes. The sensitivity estimate in PI-45 rules this out except with superpolynomially small probability for each fixed term profile. Take polynomial unions over rows, **not** exponentially many advice words in this part.

For the quantifier over D use [L39a](../L/cycle39.md) fresh constants after each earlier N,J,D. In each finite fragment N≥W on eligible requests, J and all terms have a fixed polynomial bound in W. Sample a bank at all possible bounded dimensions before selecting the requested list by shallow multiplexing. Each current D is fixed when its fresh data are drawn, so the planted estimate applies uniformly. At fixed other tapes later dimension choices, advice and offered evaluations remain shallow in a varying hidden vector. Include all later exclusions. A finite union and the generated hull argument give the stated model. One full gate vector contains every answer, so no collection of independently supplied traces is required. Outside a model, the same estimate bounds polynomially many fixed-depth, polynomial-size joint generators for x and the vector. It gives no arbitrary computation-time bound.

## A44b · Fractional multiplicities for a shared adaptive archive

Assume P ≠ NP. Fix rational 1≤a≤2, ξ>0, gap tolerance η and dictionary exponent C as in D44a. There exists one family as in D44a retaining the program failures and marked-clause gap, now with the following bound for every fixed polynomial experiment, on arbitrarily long satisfiable members. Simultaneously over all its dictionaries, satisfying assignments, and predictions by T disjoint placed substrings in the sense of D44a, absolute signed excess is strictly below

    N^ξ ( M^((1+a/2)/(1+a)) + M^(a/(1+a)) T^(1/(1+a)) ).

Failure requires one experiment violating some conclusion on every sufficiently long satisfiable member of that family. Choose a according to the splice horizon before building the family. For T≤M^τ and fixed rational 0≤τ≤1/2 choose a=2−2τ to get the exponent (2−τ)/(3−2τ) on M, up to arbitrarily small power losses. This improves the √M floor inside D44a's square root when τ<1/2. For many reconstructions of possibly different solutions of **the same** X, using any of the archived dictionaries, the same bound holds on the mean absolute excess with T replaced by the mean number of pieces, by concavity. This permits arbitrary shared preprocessing and fanout. It charges placements at the outputs, even when a single stored computation generates all copies. It cannot lower bound the number of distinct stored words or executions.

### Proof

Take a smaller rational ξ if necessary. Use D44a with k>max(20,10/ξ), q and K as there, choose t large enough that m=at is integral and (1+6(C+3))/m<ξ/4. Set j=m−1 and inner length n=2^ceil(a log₂ q)−1. Thus n=Θ(q^a), L=qn and j log₂ q fits into t ceil(a log₂ q) dimensions. Use the same linear embedding, width-three layers and marked clauses, increasing the constant number of equal chunks to 16t if needed. Chunk lengths are eventually between two and (log₂ n)/4. The auxiliary cost O(s q n^(1/4)+s L^(3/5)+s) is o(q√n) throughout 1≤a≤2 since s≤q^(1/k). This leaves M=Θ(qn), N=Θ(M²).

At one layer and block i, for symbol z use integer weight w(i,z) equal to the maximum floor((score²/h)^(1/a)) over all single placed fragments with h>0 nonabstentions, zero by default. Integer comparisons suffice. The dictionary gives at most B=q^(6(C+3)) local possibilities eventually. Expand the 2t-th moment of the signed score as in D44a. The full dual BCH code has 2t-wise independent bits by the BCH distance in [Guruswami–Rudra, Theorem 10, p. 11](https://people.eecs.berkeley.edu/~venkatg/pubs/papers/soft-dual-bch.pdf#page=11). Its size is (n+1)^t. By nonnegativity and injectivity into this full code,

    ∑_z w(i,z)^m ≤ B (2t)! (n+1)^t.

No independence assumption on the embedded subset is used. Choose interpolation degree D=ceil(A_t (n+1)^(1/a) (q B K^j)^(1/m)) with large fixed A_t, and D44's outer powering parameter. The m-variable multiplicities cost O_t(q B (n+1)^t) conditions, dominated by the weighted monomial count Ω_t(D^m/K^j). Thus on hard yes inputs the true symbols obey ∑_i w(i,z_i)≤D simultaneously. Indeed exceeding D gives a root by [D36a](../D/cycle36.md), extracted in polynomial time and tested against the residual source. Combine this algorithm with the D40c gap and program tests exactly as in D44a. The gap premise is [Håstad, Theorem 6.5](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/max3satl.pdf#page=37). All parameters are fixed before the experiment, D=O(q^(1+ξ/2)), and field, dictionary and simulation costs are polynomial, with no joint native clock.

Write u_i=1+w(i,z_i). In each block separate the first fragment from the p_i subsequent fragments. Across a layer ∑p_i≤T since each subsequent fragment starts at a new piece inside that block. The first fragments contribute at most √n ∑ u_i^(a/2)≤√n q^(1−a/2)(q+D)^(a/2). The others in block i have absolute total at most min(n,√(n p_i) u_i^(a/2)) by disjointness and Cauchy–Schwarz. Bound the minimum by the geometric interpolation with exponent 2/(a+1) on the second term. Hölder then bounds their total by

    n^(a/(a+1)) T^(1/(a+1)) (q+D)^(a/(a+1)).

Sum over constantly many layers, absorb the auxiliary variables and use N=Θ((qn)²) to get the displayed strict bound. In particular when one shared archive supplies R exact hypothetical reconstructions of this X, total placements must be Ω(R M N^(−(a+1)ξ)) for sufficiently small ξ. Free choice of solutions and placements does not reveal which formula a responder will actually select.


## Independent review and controls

* R44a passes. Holding Y fixed throughout an epoch cancels arbitrary F in the new equations. A repeated selection contradicts the fitted slope on that same group. A full-feature dependent row cannot contradict the fit unless the enlarged system is inconsistent. A failed greedy ordering has a certificate on the earliest member of the unplaced set. The rank count uses one shared feature row for all bits in a group and at most U fresh groups per epoch.
* R44b,c pass. On passing from S to its radical for a chosen form the drop in dimension of S∩W is at most half the drop in S by nondegeneracy of the quotient. Freezing the earlier prefix on the resulting flat contains the current point, and the full codimension is below the trial distance in R41a. Discrepancy descent needs at most the original support size in cube steps. The nested projection uses labels even when another scale is selected. This does not supply a theorem on selected groups alone.
* D44a,b pass. The multiplicity bound is the a=1 case above with B=q^(4(C+3)) adequate since N=Θ(q⁴) there. The marked clause inference retains the gap source and ratio. In D44b, four-wise signs suffice even with one polynomial shared across all chunks. The expectation is additive after optimizing each chunk reversal, and the comparison counts M lengths, O(M⁴) polynomials, O(M) masks and at most M bits per word.

Reproduce with Python 3.10+ and assertions. I checked R44 polar and cube counts 512 and 256, D40 layer and list counts 256 and 104976 and D44's 4096 punctured fourth moments. For a finite disclosure check, at four independent selector bits, read any fixed first bit then choose one of the remaining three rows from that value. Both still-hidden bits range over all four patterns once at each leaf.

```python
from itertools import product
count=0
for first in range(4):
    other=[i for i in range(4) if i!=first]
    for plan in product(other,repeat=2):
        leaves={}
        for s in product(range(2),repeat=4):
            j=plan[s[first]]
            leaves.setdefault((s[first],s[j]),set()).add(tuple(s[i] for i in other if i!=j))
        assert len(leaves)==4 and all(len(h)==4 for h in leaves.values())
        count+=1
print(count)
```

Expected 36. Next test whether a native response circuit with uncontrolled jumps but low output placement complexity can be transformed into one common dictionary without already computing the target solution. The reported bounds do not establish NoRef₂, H40-SQUARE or unprovability over stronger theories.

