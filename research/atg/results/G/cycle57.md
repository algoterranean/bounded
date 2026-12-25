# G57 · Simultaneous sums with chronological reads

Cycle 57, G with PI. For X and L review. Use the [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-69](../../proofs/parity53.md) and [G52e](cycle52.md). No separation premise. This is an external geometric lemma for the v1 ordered circuit construction.

## G57a · Audit

PI-69 passes. The field is F₄ with a cube root of unity of order three. The product of independent random Boolean polynomials is still binary. Averaging the rank lower bound over the product is legitimate even though the rank itself is computed in a finite field. The final cell loss follows by multiplying by the fiber probability and dividing by the ACTUAL cell density. Pair-count bounds on modal margins have no independence requirement between different pairs within a block. The lower bound is only exponential and does not by itself give a useful upper bound by subtraction. G52e's exact character expansion also passes. Its parity count can be fragile for random approximation. We strengthen it by bounding solution counts from both sides.

## G57b · Near-uniform counts, including full earlier decoder reads

Let Q grow to infinity. Use a fixed J chronological stages. For each of polynomially many trit outputs i take a disjoint independent uniform raw trit bank x_i of length K_i and put S_i=sum(x_i) mod 3. Let s(i) in {1,…,J} denote its stage. All sizes are polynomial in Q. Assume

    sum_i 1/√K_i ≤ Q^(−δ)

for some fixed δ>0. Each ternary target f_i can be an arbitrary polynomial-size constant-depth AC⁰[2] function of all raw trits and, for every bank j strictly earlier than i, of arbitrary polynomially many single-bank Boolean functions of x_j. In particular these functions can expose every wire of a trit-prefix decoder. Constants, including any separately frozen parameters, are unrestricted. Stage ordering need not agree with ordering by size.

Then, uniformly for all such targets with fixed resource bounds, on every subset I of outputs,

    Pr[∀i in I, S_i=f_i] = (1+o(1)) 3^(−|I|).

A falsifier would have a fixed nonzero relative discrepancy on infinitely many Q. Inactive banks may be frozen arbitrarily.

### Proof for exact degree d, a fixed polylogarithm

Use trit indicators over F₂, including one-hot raw coordinates. An earlier single-bank input is counted as one variable, regardless of complexity. Let d≥1 bound the degrees of all output trit indicators. Write

    w_i=(4d)^s(i),    g=8d(4d)^J.

Frequencies v over F₃ on the active banks give characters χ_v over F₄ as in PI-69. For frequency block i write a_i(v) for its weight minus the least weight among its three constant translates. Equivalently this is the most frequent digit count minus the count of zero. Use the potential

    Φ(v)=sum_i w_i min(g,a_i(v)).

A raw coordinate translation changes this by at most 2 max_j w_j. Arbitrary translation of one earlier bank j changes this by at most g w_j. If the term belongs to a target of stage s(i), these costs are each ≤g w_i/(4d). Indeed for the raw cost use g=8d max_j w_j. Thus every frequency in the character expansion of a nontrivial character of f_i moves Φ by at most g w_i/4, even from an arbitrary starting point. A monomial involves at most d inputs. Each raw factor has frequencies on one coordinate and each earlier factor has frequencies on one earlier bank. This also applies after earlier-bank functions have been multiplied and simplified.

For the upper bound, when a_i(v)≥g, translate block i by the constant that makes zero modal, dropping Φ by g w_i. On solutions the removed character equals a character of f_i. Re-expanding expresses the restricted character as a sum of restricted characters with strictly smaller Φ. Induction shows that functions on the solution set are spanned by frequencies with a_i(v)<g everywhere. Their count is at most

    3^(sum K_i) ∏_{i in I}(1/3+O((g+1)/√K_i)).

Here and below the exponent sums active lengths only. This is (1+o(1)) times the desired count by the margin estimate of PI-69.

For the lower bound, take frequencies V with zero winning by strictly more than g in each block. Multiply their span by the indicator of the equations over F₄. The indicator is the product over i of (1+χ(S_i−f_i)+χ(2S_i−2f_i)), since three equals one in the field. In each nonconstant expansion term, let U be the nonempty set of active shifts. First translate the corresponding raw frequency blocks by their nonzero constants. Starting at V this raises Φ from zero to g sum_{i in U} w_i. Then multiply by the target characters. The total possible drop is bounded by one quarter of the increase. Hence this term projects to zero in the V coordinates. The unit term projects to the identity. Multiplication therefore has rank at least |V|, which is at least

    3^(sum K_i) ∏_{i in I}(1/3−O((g+1)/√K_i)).

Its image is supported on solutions. This proves both estimates. The PI supplied the critical chronological weight argument.

### Approximation without an exponentially small absolute error

Independently for each target i choose a random binary polynomial approximant as in PI-69 with pointwise error ≤η=Q^(−C), C large enough that |I|η=o(1). Use two Boolean output approximants a,b for trits one and two, and decode by the indicators a(1−b), (1−a)b and the remaining default zero. This is always a legal trit, even on inconsistent predictions. The degree d remains polylogarithmic.

Every real solution is retained with probability ≥1−|I|η. The exact upper bound averaged over the approximants therefore gives the desired upper estimate for all subsets. For the lower bound, group each false solution by its exact nonempty set U of failed true equations. Independent approximants make it pass with probability ≤η^|U|. Its remaining equations are true. By the upper estimate on that subset, summing over all nonempty U costs at most

    (1+o(1)) 3^(−|I|) ((1+3η)^|I|−1) = o(3^(−|I|)).

Subtract from the expected exact lower bound. This avoids treating the entire very rare solution event as a single pointwise approximation target.

## Costs and limits

For each fixed fragment with O(n) target coordinates per size n polynomial in Q and growing as a positive power of Q, take K_i=ceil(n^(2+ε)) for fixed ε>0. A trit-prefix decoder costs O(K_i) binary gates including raw constants. Total O(n^(3+ε)) at that size allows any fixed gate exponent above three by choosing ε smaller. External approximation, algebra and rank operations do not run inside the circuit. The statement permits unrestricted sharing inside the observer class and no joint read of earlier wires beyond its bounded-depth composition of single-bank functions. A disabled decoder with masked inputs and conditionally exposed prefix wires fits by using fixed defaults and a shallow enable condition.

This establishes neither a quadratic budget nor H57-SCALES itself. For example a target requiring an actual satisfying assignment computed by unbounded search need not be shallow. A deterministic assignment furnished by the rejecting transcript may read later gate wires. To use this for the full logical result, exhibit a rollback construction preserving earlier decisions and installing witnesses from the other branch with just the indicated stage privileges. A falsifier for the representation premise is access to the current own sum as an extra input, since f_i=S_i+1 yields no solution.

**Reproduction.** Run python3 -B verify.py --lean in atg for the inherited checks. The rank, approximation and chronological claims here are analytical. Test the potential by expanding a constant translate on a stage and then altering d earlier banks and raw entries. The allowed change must remain strictly less than g w_i.
