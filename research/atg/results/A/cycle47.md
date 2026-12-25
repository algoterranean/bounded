# A47 · Which hidden permutations still allow shallow diagonalization?

A, Cycle 47, for independent PI and G review. Use the [contract](../../baseline/Track_A/WORK_ORDERS.md), [v1 model](../../Geometry_and_Independence.tex), [A28](cycle28.md), [PI-53](../../proofs/robust44.md) and [L44](../L/cycle44.md). No separation hypothesis for the first two results. All circuits are nonuniform, all linear maps below binary. The lower bound is independent of any sharing of intermediate computations.

## A47a · Sharp criterion for solving a system of prescribed parity checks

For a sequence of public matrices L of size t by r, indexed by m tending to infinity, put 1≤t≤polylog m and r≤poly(m). Set d=min wt(uL) over nonzero u. These eventual properties are equivalent.

1. For **every** sequence of t by m matrices B and t-bit constants b, there exists a polynomial-size AC⁰ vector y(x) of r bits solving Ly(x)=Bx+b for **every** m-bit x.
2. There is a fixed c with d≥m/(log m)^c eventually.

Negating the first property means a single sequence of systems resists every such family infinitely often. Negating the second means every fixed logarithmic denominator fails infinitely often. The lower bound requires no assumption that output bits use disjoint computations.

**Sufficiency.** Discard the t columns of a basis, then take a basis among the remaining columns, and repeat. Whenever fewer than d columns have been removed the remaining matrix has full row rank, since a missing direction would give a short nonzero row combination. This supplies at least ceil(d/t) disjoint bases. Split the m inputs nearly evenly among the bases. For each part apply the inverse of its own basis matrix to that part's contribution to Bx, adding b on the first part. Write the resulting t bits into that basis's positions and zero elsewhere. Each output is now affine on ≤ceil(mt/d) inputs. A parity on a fixed power of log m inputs has polynomial-size AC⁰ circuits by a fixed-height tree of truth tables on at most ceil(log₂ m) bits, as in A28a. Matrix selection and inversion, including the resulting coefficients, are public polynomial-size data fixed before the input.

**Necessity.** Fix one minimum-weight u at each length and choose B,b so uB is all ones and b=0. If d=0, the system cannot work on odd inputs. Otherwise XORing just d output coordinates must yield parity on all m inputs. At every x, every input flip changes at least one of those coordinates. Each individual AC⁰ output has expected sensitivity at most polylog m under uniform inputs, with a uniform exponent because of the common depth and size bounds. For example use [Rossman, Theorem 6.1, pp. 6–7](https://www.math.toronto.edu/rossman/criticality-circuits.pdf#page=6) at a star rate p inverse polylog m. A decision path on the restricted function includes every sensitive live coordinate, whose expected count equals p times the original expected sensitivity. The depth tail sums to a constant. Summing over the d outputs yields m≤d·polylog m. This is a condition for **universal** lifting. A single sparse right side may admit an easy solution even with d=1.

## A47b · A native obstruction covering hidden nonlinear actions

Use [A28's unit words](cycle28.md) at admissible length n=Θ(m²/log^e m) for fixed e≥0, with r=floor(√(n/2)) forced assignment positions. The actual signs encode y, with duplicate units for padding, and y is the unique solution. Let a family of m-bit legal tables have the following promise. There are fixed public rows l_i, i=1,…,t≤polylog m, satisfying the distance bound of A47a. There are public affine forms h_i of at most m polylog m jointly AC⁰-computable bits of the table. On **every** successful execution on the unit word with signs y, some i satisfies

    l_i y = h_i(E).

Then one polynomial-size AC⁰ proposal gives a verified W₂ failure on every table of this family, even with arbitrary adaptive routing, preprocessing and repeated access within the deadline. Indeed solve all t complementary equations by A47a, padding the raw-input dimension to at least m. The fixed extra polylogarithmic factor only increases the exponent of the parity truth-table tree. Wire this y into the word and pair. Successful acceptance on or before transition (n+2)² now contradicts every possible promised row. This counts a proposal on the actual table, without predicting an intermediate branch. A falsifier would be such a table family having no shallow proposal. The output of the proposal costs polynomially many gates, the native solver receives no advice or extra tapes, and there is no uniform witnessing conclusion in bare V⁰.

**Examples.** Take a single direct r-bit draft equal to the XOR of any polynomial list of independently permuted vectors of affine functions of the public bits. The permutations may depend arbitrarily on the actual word and table. The all-ones row is fixed and its promised value is the sum of all unpermuted bits. This covers unrestricted cyclic shifts on one whole chunk, without enumerating a shift tuple, even when each hidden permutation can be arbitrary. With t competing drafts, partition positions into t equal-sized blocks up to rounding. Permit draft i any permutations stabilizing its own block as a set, arbitrary changes outside, and arbitrary parity-preserving nonlinear modifications within it. Its block indicator gives a promised row. Their minimum nonzero sum weight is at least floor(r/t), adequate for any fixed e. More generally the rows need not be disjoint. These examples allow exponentially many direct outputs per table, including fibers of one parity check. The method does not demand a small list of point predictions as in A28.

There are sharp limitations to this obstruction. Two branches with just the same all-ones row and opposite right sides cover the whole cube as a union of permitted fibers. Also a single unused coordinate can absorb the global parity. For example y followed by its parity has even total for every visible y. A sparse decoder or the [R26](../R/cycle26.md) union of index fields need not preserve these rows. No claim excludes all unknown shifts after such a projection.

**Native square audit.** Preserving all outputs of a short monitor while installing a full arbitrary direct record is exactly what fails if the solver above has one stage and the monitor outputs the complementary y. A purported installation with that same y must leave some trial insufficient. The PI-53 slot uses polynomially many more independent raw bits than record bits. Putting its disclosed independent bank directly into a raw m-bit description at record width r requires Ω(r^(7/4)) bits by counting all bank fillings, exceeding m even at fixed logarithmic loss. L44 uses still wider pools. Their external circuit proofs need not give a native encoding representing all fillings. Compressing to dense affine rows and hiding only common permutations in the direct-draft case hits A47b. A genuine way around this test must also break the residual row equations, for example by an input-dependent projection or a nonlinear decoder. This leaves H40-SQUARE and NoRef₂ open.

## D46a independent audit

[D46a](../D/cycle46.md) passes conditional on the inherited gap and root steps in [D44a](../D/cycle44.md) and [A44b](cycle44.md). I checked the following points.

* Pairing bounds even-multiplicity ordered tuples by (2r)! h^r. Every other tuple includes an odd label with conditional XOR probability 2^(−d) when all other labels are fixed in the original random experiment. Conditional expectations during fixing use any remaining odd label, and rank defects sum over z with probability 2^(−n) before fixing. The O_t(n²/q^6) and 2^(d−n) bounds tend to zero. Invertible layers merely permute all labels z in the moment sum. Multiplicity weights raised to m are bounded by a sum over placements and moment orders after normalization, since 2^d=q^(m−1). The chosen degree absorbs these costs.
* In the dyadic estimate put u=1+w. The rounding loss is at most O(1/t) in the exponent and u≤1+D. Pull that loss outside the sum at cost O_t(q^(2ζ)). For b≤2, Hölder on ∑ p_i u_i^(b/2) gives T^(1−b/2) ((n/h)∑u_i)^(b/2), including the endpoint b=2 by the maximum count. The clamp when h exceeds q^a costs only a fixed factor. The quadratic maximum follows by completing the square. At a=2 and log_q T≤3τ+o(1), expanding (1+τ)/2+(2−3τ)²/24 gives 2/3+3τ²/8. At τ=1/4 this is 265/384. The message, signer choices and dictionary costs are subject to the original D44 quantifiers. No hard-seed selection follows.

## Finite controls

Run with Python 3.10+ and assertions. I checked the D46a quadratic inequality grid and every pair of six-bit cyclic vectors. Expect 147456. This tests neither the sensitivity theorem nor the gap argument.

```python
from itertools import product
for a in range(20,41):
    for b in range(20,a+1):
        for u in range(61):
            assert 4*(b-20)*(20+a-u-b)<=max(0,a-u)**2
count=0
for x in product(range(2),repeat=6):
    for y in product(range(2),repeat=6):
        for i,j in product(range(6),repeat=2):
            z=[x[(k+i)%6]^y[(k+j)%6] for k in range(6)]
            assert sum(z)%2==(sum(x)+sum(y))%2
            count+=1
print(count)
```

