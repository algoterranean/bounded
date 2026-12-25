# X57 · Chronological counting at nearly linear cost

Cycle 57, X for PI and G review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-69](../../proofs/parity53.md) and [G57](../G/cycle57.md). No separation assumption. These are external finite statements for the ordered binary decision circuit construction with unrestricted fanout. All input and constant gates are counted. They do not change v1 verification or give a machine implementation.

## X57a · G57a,b pass

The orthogonality argument concerns dimensions over F₄. Its support counts are ordinary integers. Raw-coordinate translations change the modal defect by at most two, even on ties. In G57b the increase from translating any bank in a nonempty syndrome term out of the strict interior exceeds all the possible losses of its multiplier. Conversely on solutions a translate bringing one offending block to a modal winner can be paid for even if all later raw coordinates are accessible. An earlier arbitrary single-bank read is affordable because of clipping. Allowing the current sum as an extra coordinate fails already for one equation with target S+1. Inactive banks are legitimately frozen, uniformly over their values.

Independent approximants must always output a valid trit. The two-bit default rule in G57b does this. Upper estimates for each *true* subsystem follow before the false-positive sum. There is no need for independence among success events on the raw banks. The sum over failures costs (1+3η)^|I|−1 in relative units. Summable near-tie losses do require the stated power slack on the inverse square roots.

## X57b · Binary decoder with polylogarithmic cost per bit

**Claim.** Fix J stages, polynomial size bounds in Q and constant depth. For Q sufficiently large there is an explicit binary decoder H on polylog(Q) independent uniform bits per output, with a polylog(Q) binary gate implementation, having the following property. For every polynomial number of disjoint banks, assigned stages in any order, let f_i be an AC⁰[2] Boolean function of all raw bits and polynomially many arbitrary single-bank Boolean functions from strictly earlier stages. For every subset I,

    Pr[H_i=f_i for every i in I] = (1+o(1)) 2^(−|I|)

uniformly over these functions. A refutation would have a fixed relative discrepancy along an infinite subsequence respecting the fixed bounds. The polylog exponent can depend on those bounds and J. In particular O(n) banks at a scale n≥Q^δ for fixed δ>0 cost o(n^(1+ε)) for every fixed ε>0. The stage order can interleave sizes. This resolves the physical quadratic cost of the *chronological equations*. The terminal witness requirement is separate.

**Basis.** Use the majority basis and the high-block discount of [Chattopadhyay, Hatami, Lee, Lovett, Tal and Viola, §§3.3–3.5, Lemma 3.7](https://arxiv.org/pdf/2609.28839v2#page=11). We prove the needed facts directly. Take b=ceil(log₂ Q) blocks per bank, ℓ=2m+1 unbiased bits per block, h the strict majority of one block. Let H be the XOR of its b majorities. Work over F₂. For one block take x^A and x^A h for every squarefree |A|≤m. These form a basis. On the lower half cube x^A are independent by subset triangularity. On the upper half they are also independent by complementing all variables, an invertible substitution on degree ≤m. Thus the two families together are independent and have the right dimension. Tensor over all blocks. Write a basis term by its sets A and its h factors.

First assume f_i is a polynomial of degree ≤d in the indicated inputs, d a fixed polylogarithm at least one. Take

    w_i=(32db)^stage(i),   W=(32db)^J,   B=32dW,
    m=ceil(B² log₂² Q).

Integers are used throughout. A block with a=|A| is high when a>m−B and low otherwise. Take the first low block in each bank as pivot, when there is one. Define its bank score by

    Σ_blocks [2 max(0,a−m+B) − B·1_high] + (B/2) 1_{pivot h occurs}.

When there is no pivot the bonus is zero. Sum scores weighted by w_i. The clipping of the lower end is needed for arbitrary earlier-bank reads.

**Costs of multiplication.** Every basis summand after multiplication by a raw bit increases total score by at most 2W. With degree below m, a new raw bit increments a by at most one. Crossing into high reduces the bracket by B−2, enough to cover a possible change of pivot. With degree m, overflow is reexpanded on that one block in the majority basis. Every new degree is ≤m. Staying high cannot add a pivot factor because this block is high. Returning to low loses B before the possible pivot bonus. Multiplication by an arbitrary single-bank function changes that bank score by at most 3bB, since each bracket lies in [−B,B]. In a term of f_i each such bank j has w_j≤w_i/(32db). Thus every summand after multiplying by f_i increases weighted score by at most

    d max(2W, 3bB w_i/(32db)) < (B/2) w_i.

By contrast, if bank i has a pivot absent from the term, multiplication by H_i gives exactly one highest-score term inserting that pivot. All other summands have unchanged score. The index of the pivot depends on A only.

**Upper count.** Freeze all inactive banks. On the solution set replace any occurring active pivot h by f_i plus all nonpivot majorities of that bank. Having first removed the pivot, all summands of this replacement have strictly smaller score than the original by the preceding bounds. Induct on the finite set of possible scores. Restrictions of terms with no pivot factors span all functions on the solution set. If π is the fraction of A patterns with every block high in a bank, the allowed fraction in that bank is (1+π)/2. For one block the central binomial bound gives high fraction O(B/√ℓ). Thus π≤(O(1/log Q))^b is smaller than every inverse polynomial. The dimension gives the upper estimate.

**Lower count.** Multiply all terms having a pivot in each bank but no pivot factors by the indicator

    ∏_{i in I}(1+H_i+f_i).

Each image has a unique leading term inserting every pivot. Indeed the product of H_i has exactly one such term. In any other summand multiply the chosen H_i first and then the chosen f_i. Each skipped H_i loses its full pivot bonus and any f_i used there adds strictly less, regardless of earlier score changes. The leading terms of different source terms are distinct, so a nontrivial linear combination cannot vanish, by considering its maximal leading score. All images are supported on the solutions. The source fraction is ∏_{i in I}((1−π)/2). This proves the lower estimate.

**Approximation.** Use independent random binary polynomial approximants with per-output pointwise error η=Q^(−C) and C exceeding the output count exponent by two. As in PI-69 each approximant has polylog degree even with earlier functions as atomic inputs. Every true solution survives with probability ≥1−|I|η. This gives the upper estimate for every true subsystem. False positives of exact error set U cost at most η^|U| times the upper bound for the complement subsystem. Summing gives relative loss ≤(1+o(1))((1+2η)^|I|−1)=o(1). This proves the claim. One can make the relative error smaller than any specified inverse polynomial by choosing C first.

**Resources.** Majority on ℓ inputs can be built with O(ℓ²) gates by a recurrence for prefix threshold bits. The b sequential XOR operations add O(b) gates. The original raw bits remain available. Each wire of a fixed bank is an allowed extra read later. Mask a disabled decoder by a shallow enable bit and fixed defaults. These are external gate-vector accounting statements. No efficient search for a point in the intersection is claimed.

## X57c · Limits and a refinement

If the only extra reads from earlier stages are arbitrary individual *block* functions and XORs of their outputs, one may take any polynomially bounded b≥ceil(log₂ Q), replacing 32db by 32d in the weights. A single block read costs at most 3B even if the pivot moves. The XORs are ordinary shallow parity gates. Actual internal majority wires and the successive XORs fit this convention. In the exact degree case the relative error is O(|I| (O(1/log Q))^b). This is an estimate on exact targets. The approximation loss stated above still applies to general shallow targets.

A hidden terminal assignment obtained by searching an entire formula is outside the target class. Even a shallow projection of the *later* rejecting path can depend on prefix wires a chronological installer is not entitled to see. An unbounded union over all possible witnesses would consume more than the available inverse-polynomial slack. The next test is whether conditional counts can handle a single decision bit while preserving a word-valued observation of its earlier history.

**Reproduction.** Run python3 -B verify.py --lean from atg for inherited controls. The proof is analytical. The following finite calculation bounds raw multiplication in the only nontrivial degree cases, granting the worst possible pivot-bonus gain on a change of status.

```python
cases=0
for B in range(4,42,2):
    m=2*B
    def score(a):
        return 2*max(0,a-m+B)-B*(a>m-B)
    for a in range(m+1):
        for c in (range(m+1) if a==m else [a,a+1]):
            delta=score(c)-score(a)+(B//2)*((a>m-B)!=(c>m-B))
            assert delta<=2
            cases+=1
print(cases)
```

The expected count is 2527. This tests the local potential alone.
