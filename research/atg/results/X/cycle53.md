# X53 · Joint decision failure with near-linear gates

X, Cycle 53. Independent check of [G52](../G/cycle52.md) and strengthening of [X52](cycle52.md), for PI review. Use the [contract](../../baseline/Track_A/WORK_ORDERS.md), [claim template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [paper](../../Geometry_and_Independence.tex) and [PI-62–64](../../proofs/aggregation50.md). All claims here use elementary external estimates, without the correlation theorem imported in G51b or X52. No complexity separation, change to the native machine or claim of priority.

## Statement

For each fixed rational ε>0 and each fixed prime power p^a separately, use the true universal expansion naming nonuniform AC⁰[p^a] functions with unary number cost and bounded formatting. Its reduct satisfies the corresponding V⁰(p^a) with the usual prefix-residue axiom, since each prefix residue has a named parallel implementation with its universal local checks. In particular this covers V⁰(2). There is no simultaneous mixed-modulus assumption.

For admissible n (3 divides n) and an ordered circuit D of at most n^(1+ε) gates let Point mean that all n-bit words have a full internal evaluation accepting exactly the internally satisfiable original v1 words. Consider the sentence

> At every admissible n, every such D satisfying Point and every represented list of n raw words of length n admit a single string of n bits agreeing at every row with the corresponding decision.

This assertion and the version requiring all actual evaluations jointly are true in the standard structure and independent in both indicated bases. Negation of the displayed assertion requires one n,D and one list on which every candidate string disagrees at some index. We construct this stronger countermodel even with an assignment available on individual acceptance. Ordinary finite concatenation excludes a proof of negation by soundness. We can impose an arbitrary specified standard floor below n. This leaves the statement with an existential internal floor open. The word “every” at the outside does not make the entire sentence universal open.

## X53a · Near-linear preprocessing

Use [X52b](cycle52.md)'s representation. Let N₀=n/3 tokens and J₀ a power of two comparable to c log₂ n with J₀≤c log₂ n, where c=min(ε,1)/20. Tag malformed input and force its key to a common default. Check local token grammar and endpoints by binary trees. The empty conjunction passes and an empty clause is retained. For each possible clause of less than J₀ tokens store presence anywhere as an entire clause. Comparing every possible starting position against each of <8^J₀ sequences costs O(n J₀ 8^J₀)=o(n^(1+ε)) gates.

Long clauses have token length in some dyadic [j,2j), j≥J₀. At each multiple z of j find the last opening at or before it and the first closing at or after it. Retain that clause iff its length is in the stated range and z is the first multiple in its interval. Include the delimiters when counting. Missing endpoints yield a vacant record. Every such clause gets exactly one record. The window from z−2j to z+2j, clipped to the word, contains the whole retained clause. Use the following shared summaries.

* At each token compute previous and next nonstroke positions, signs, nearest opening and nearest close with absence flags. A binary tree storing the first or last eligible token of each block selects one of its child records by a flag. Assemble each requested interval from O(log n) disjoint blocks in order. This costs O(n log² n) gates including all offsets. The value at any merge is described directly by a marked position and absence on the appropriate subinterval. Internal subexpressions of that selection use only the child summaries and flags.
* At a stroke the preceding sign position and following run terminator give the interval and length. Check their types, defaulting to zero if absent. Length subtraction, comparison and constant multiples have direct interval or carry formulas. Ripple carry gates have shallow synthesis by OR of preceding generate events with intervening propagates. No variable multiplication or division is needed in these operations. In particular z is the first multiple iff its offset from the opening is <j.
* Set b=ceil(√j). For short names i≤b, store two sign presences per i. Within this window, for each dyadic u≤b inspect each multiple of u against **all** i in [u,2u) up to b and both signs. Require a stroke of a run of length i, correct sign and containment in the retained clause. A qualifying run always has such a multiple. The number of comparisons per u is O((j/u+1)u)=O(j), each costing O(log n) gates. OR by sign and name. No lookup table indexed by variable data is assumed. All comparisons across u cost O(j log² n).
* For names >b inspect the O(√j) fixed multiples of b in the window. Keep a slot for each, tagged when it lies in a long run inside this clause. Copy the sign and O(log j)-bit binary name in that case. Duplicates are harmless. Every long run contains an anchor. This costs O(√j log n) gates.

All invalid or unused fields take deterministic defaults. Each OR subtree is a direct existential test on a fixed subset of positions. All intermediate gates, including comparisons on invalid words, therefore have polynomial-size AC⁰ descriptions of fixed depth using the raw word. The long part costs O(n log³ n) since each scale has O(n/j) windows. Its length is O(∑_j n log(2j)/√j)=O(n log log n/√log n). Include the short part and tags. Equality of keys preserves satisfaction and the maximum name with no width or occurrence restriction. A sorted name/value list of O(√n log n) bits suffices for a witness, by the total stroke count. Expansion through the largest name with zero gaps is shallow by equality and OR. This expansion is an external witness projection from inspected record wires. Only a single decision output is needed in D.

Thus a payload with key, flags and witness has length L=O(n log log n/√log n)=o(n) bits. Pad to L≥n/log n. Both inequalities matter below. Alternatively, choosing J₀ of order log log n gives O(n polylog n) preprocessing with a somewhat longer o(n) key. Neither cost calculation alone supplies the dense size spectrum at the exact exponent two in H50-QUAD.

## X53b · G52 audit and independent transfer estimate

Write q for the alphabet size here, distinct from the gate count. Take q=3 for p≠3, q=2 for p=3. Work over a finite extension of F_p with a primitive q-th root of unity. For q=3 a root of z²+z+1 is available in a quadratic extension if it is not already in F_p, and for q=2 take −1. Characters of an array of q-ary symbols are a basis by ordinary orthogonality since q is invertible in this field.

**Approximants.** Replace each OR by independent random F_p linear forms, testing a form for nonzero by raising to p−1, then taking the OR of O(log n) results by multiplying complements. Error is inverse polynomial of any prescribed order on each fixed Boolean input. AND uses complements. Counting gates for residue modulo p^a have exact constant-degree tests. For Boolean z_j the coefficient of t^(p^i) in ∏(1+z_j t) is the i-th base-p digit of ∑ z_j in F_p. Indeed the product is (1+t)^s for count s, which factors into the digit powers of (1+t^(p^i)) by Frobenius. Lower positions together cannot reach p^i. Compare all a digits to a specified residue by zero tests. Union bounds on true gate inputs now give fixed-depth vector approximants of degree d=polylog(n), pointwise correct except with probability n^(−10). Constants depend on the fixed resource profile. An input indicator of a symbol has Fourier support on just its own coordinate, hence a polynomial of degree D only uses frequencies of weight at most D.

**Global estimate.** G52b's use of translated independent evaluation points is valid. The rank after multiplication is at least the original dimension times the nonzero fraction. Distinct frequencies in the D-neighborhood of its chosen V cannot lie in the same coset modulo the row space, since each would be the strict unique lightest element. Thus restriction to any target coset of the kernel is injective there. In the trit bias estimate a shift has expected weight increase τ per affected position. The squared likelihood ratio has expectation (1+2τ²)^N. Both the row union bound and the Cauchy–Schwarz lower bound follow at the displayed constants. The trit version applies directly to X53a's shorter key since N=Θ(n^(1+γ)), L≥n/log n imply nd=o(√(LN)) at every fixed γ>0. G52c needs the product of independent approximants only for one-sided amplification. Its false-positive term n^(−10n) is negligible even after the density comparison, and its true-positive loss is ≤n^(−9).

**Independent block proof.** This also gives the stated prime-power extension. Fix γ=min(ε,1)/4 and K=ceil(n^γ). Let A be an L by M full-rank matrix over F_q with M=Θ(L) and nonzero row words of weight at least δM for a fixed δ>0, cheap to apply as below. For raw bank x of M blocks of K independent symbols let B(x)=A times the vector of their q-ary sums. Nonzero row words of B shift at least δM entire blocks by nonzero constants.

For D=nd let g=ceil(2D/(δM))+1. Then g=o(√K) by the lower bound on L. Take V to consist of frequencies in which zero occurs at least g times more often than any other symbol in **each** block. For a uniform frequency the chance of two specified counts differing by ≤g is O((g+1)/√K). Condition on the total of the two counts, which is ≥K/q except with probability O(1/K) by variance. Then the split is fair binomial, and its largest atom is O(1/√K) at those totals by the central binomial bound. By symmetry zero has the requisite lead with probability ≥1/(2q) for large n. Thus |V|≥q^(MK)(2q)^(−M). A nonzero row shift increases the weight of each v∈V by at least gδM>2D.

Let P be Boolean valued of degree ≤D and density ρ. Its product with the character span of V has rank ≥ρ|V| by translating any basis of evaluation points to intersect the support in at least this many points. Its frequencies lie within D changes of V, hence are strict minimum weights in their respective cosets as above. Their restrictions to each B(x)=b are independent. Consequently on each such coset the density of P is at least q^L(2q)^(−M)ρ.

For any AC⁰[p^a] bank test H of density μ≥n^(−n), take P the product of n independent approximants. It has degree ≤nd, expectation ≥1−n^(−9) on H and ≤n^(−10n) off H. Averaging the preceding transfer inequality yields

    Pr[H | B=b] + n^(−10n) ≥ q^L (2q)^(−M) (1−n^(−9)) μ.

Since M=Θ(L)=o(n), multiplying by q^(−L)/μ gives Pr[B=b | H]≥(2q)^(−M)/2 uniformly in b for all sufficiently large n.

**Physical cost.** For fixed h>4/min(ε,1), put s=ceil(L^(1/h)) and M=(8s)^h. A random s by 8s matrix has distance at least s/4 with positive probability. For each nonzero combination the chance of ≤s/4 nonzeros is bounded by (s+1)(32e)^(s/4) q^(−31s/4), using the binomial bound on possible nonzero positions and the probability of all prescribed zeros. Multiply by q^s. Tensor h times, retaining L rows. The distance is ≥(s/4)^h by encoding along axes in turn. After one axis each nonzero fiber gives at least s/4 nonzero slices, and the other axes encode those slices separately. Thus δ=32^(−h) suffices. Applying A costs O_h(s^(h+1)) gates. First summing the blocks costs O(MK) gates by constant-alphabet operations. Encode bits using symbols zero and one. Mask raw symbols to zero at a disabled slot before any addition. All this costs o(n^(1+ε)) per slot even after including key comparisons. No resampling algorithm runs inside D.

## X53c · Output-bit failure

Use m=floor(n/(q−1)) independent blocks of U=ceil(n^(1/6)) q-ary symbols, collectively x. List q−1 rows per block asking whether its sum equals each nonzero symbol, with a constant row if needed. Each row is an original v1 instance. Encode a one-hot running sum by a constant number of binary gates per position, with inputs pinned by unit signs and an asserted terminal state. Tseitin clauses enforce local gate equivalences. The O(U) names give O(U²) tokens. All lengths are fixed independent of x and padding uses eight- and eleven-token tautologies. Each raw row bit is constant or a literal of one input indicator. Only correctness in the standard finite construction is needed.

Here is an independent joint prediction check of G52a sufficient for this application. Pointwise approximants to all predicted indicators together have degree d=polylog(n). Fix polynomials retaining at least half the joint success and call that set S. On S every character of one block sum has degree ≤d using the predicted indicators (the missing zero indicator is one minus their sum). Every frequency is the sum of a frequency with zero weakly modal on each block and a constant shift per block. Hence on S every character lies in the span of frequencies at distance ≤md from the weakly modal family. The restricted characters span all functions on S, so the size of this neighborhood bounds |S|.

With probability bounded below by a positive constant on one block, the count of symbol one exceeds that of zero by at least c√U for a small constant c>0. This follows by the pair-count estimate above and symmetry. Independent blocks give exponentially small probability in m of fewer than a fixed positive fraction of such events, by the elementary exponential moment bound for Bernoulli trials. Each such block needs ≥c√U/2 edits to make zero weakly modal. As d=o(√U), the neighborhood has fraction exp(−Ω(m)). Thus predicting the entire list on independent uniform x has success exp(−Ω(n)). No external correlation conjecture is used.

**External parameter audit.** Include x and the list as ground generators linked by the shallow layout. Include the external functions G for answers and I for discrepancies of [X52d](cycle52.md). For each marked ground n-bit candidate Y demand that G on the row at I(Y) disagree there. Close the finite obligations under evaluation predecessors, including calls nested inside I arguments. During resampling x is fixed, so I(Y) is a first differing index against a constant target. Equality of the query history and earlier prefix guards remains shallow. When bounding the bad event instead, fix all raw banks and let x vary. Guess each I reply (there are only n possibilities per call), then every actual G output is shallow in x because the fixed banks have constant histories conditional on their enables. The preprocessor has shallow values at every wire by X53a. Full raw constants may be seen, and earlier replies must be recomputed on changed banks. There is no need to guess the list or the queried words in the joint success bound. Finitely many terms and index guesses multiply the probability by only a polynomial.

As in G52d use one slot per ground evaluation call, J slots in each finite fragment. Freeze the other slots and x before applying X53b to the cell of O_J(n) history bits. Discard mass from cells below n^(−n). Otherwise resample within the same cell conditional also on a target payload, using actual SAT truth and a canonical assignment at this finite step. Repeated keys use the earlier answer. Prior decisions and verified outputs remain valid because the original query words and earlier prefix matches are protected. The density rises by at most 2(2q)^M per step. Thus the total discarded mass is ≤J exp(O_J(n)) n^(−n), and final density relative to the original product is exp(O_J(L))=exp(o(n)). This cannot exhaust the joint prediction bound exp(−Ω(n)). A realization survives all exclusions. Each finite fragment fits the cap eventually, since J is fixed before n grows. Compactness and the generated hull give the claimed failure of aggregation. The witness function I only enforces discrepancy with an actual individual evaluation, without naming a truth bitmap inside any comprehension scheme.

The same proof works for lists of order n/(log n)^α for fixed rational 0<α<1/2, since the record length is still little-oh of the row count. The conclusion concerns one nonstandard length. A cofinal construction across widely separated lengths needs additional ideas.

## Controls

The falsification tests are a signed literal lost in the grid construction, a coset missing a dense event at the specified budgets, or an undisclosed dependence on x when conditioning. The following check enumerates all runs in clause windows through j=16 and verifies both grid rules. Run with Python 3. The shared harness python3 -B verify.py --lean covers inherited tests. These checks are finite diagnostics only.

```python
from math import isqrt
cases=0
for j in (1,2,4,8,16):
    b=1+isqrt(j-1)
    for left in range(1,j+1):
        for size in range(j,2*j):
            z=j
            right=left+size-1
            assert left<=z<=right and z-left<j
            for start in range(left,right+1):
                for length in range(1,right-start+2):
                    step=(1<<(length.bit_length()-1)) if length<=b else b
                    p=((start+step-1)//step)*step
                    assert start<=p<start+length and z-2*j<=p<=z+2*j
                    cases+=1
print(cases)
```

Expected count 81499.
