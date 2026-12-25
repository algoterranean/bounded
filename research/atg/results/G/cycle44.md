# G44 · Adaptive selectors in ternary challenges

G, Cycle 44, for independent review. Use the [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md) and original [v1](../../Geometry_and_Independence.tex) encoding. These are unconditional external estimates. A flag tests an offered solution by [L22](../L/cycle22.md), possibly obtained from a supplied computation. The native table and inclusive quadratic clock are unchanged. The new ingredient is a restriction on **how a rival selector is predicted**, not on the clock.

## G44a · What a successful selector must change

Use [G40a](cycle40.md) with a binary code of minimum distance δR, δ fixed positive. Freeze the planted selector σ and chosen increments. Let x be the R independent uniform unchosen differences modulo three. Let an AC⁰[2] circuit of fixed depth and polynomial size in R flag successful recovery of any solution with selector z≠σ, and supply that solution. A successful evaluation or native trace can be tested by the same flag. Allow the normalized short path gates of [X36b](../X/cycle36.md) under its fixed budgets.

Resample k uniformly chosen coordinates of x independently to get y, where k≤R grows faster than every fixed power of log R. If p is the probability of flagging, then

    Pr[both flags and dist(z(x),z(y))≥δR] ≥ p² − R^(−ω(1)).

Indeed, condition on the resampled set and common coordinates. Conditional joint probability is the square of the conditional flag probability, so averaging gives at least p². Conversely, first fix a successful x. The difference c=z(x) XOR σ has weight at least δR. Except with exponentially small probability in k, at least δk/2 resampled coordinates meet it. For an elementary tail, writing H for the intersection size, expand 2^(k−H) over subsets of sampled positions missing the support. Sampling without replacement gives expectation at most (2−δ)^k. Markov gives the claim since (1−δ/2)2^(δ/2)<1. Fix also all new coordinates outside c. A success at y with z(y)=z(x) certifies the sum of the remaining independent trits via the last register, after subtracting constants. X36b gives R^(−ω(1)), uniformly. Apply distance to every other pair. This argument tolerates a partial flag. Failure requires a fixed inverse-power deficit infinitely often. In particular inverse-polynomial success forces Ω(R) changes with conditional probability tending to one among successful resamplings.

## G44b · Adaptive parity queries, with arbitrary leaf functions

Fix any integer C≥1 and constant distance δ>0. For any binary selector code of length R and distance ≥δR, thicken each of its two increments at each position to the sum modulo three of L pairs of fair independent bits, where L is a sufficiently large **constant** depending only on C and δ. Keep the shared running sum of [G40](cycle40.md). After fixing σ, its increments including every chosen bit, and independent data, there are 2LR hidden bits. No hidden data enter the supplied answer except through raw projections. Given any polynomial list of binary parity decision trees of depth ≤CR on the hidden bits, the probability a fixed-budget circuit as above flags a correct rival solution whose selector is predicted by any tree is R^(−ω(1)). Each tree can depend on frozen data. Its next arbitrary binary linear query and eventual leaf word may depend without restriction on the preceding answers. The flag and recovery may use the full raw input. A counterexample would require a fixed C, fixed polynomial and circuit budgets and inverse-polynomial success infinitely often with the indicated L. This allows in particular any dense R-bit affine sketch followed by arbitrary postprocessing.

**Dummy toggles.** Write each pair as (u,u XOR b), where u and b are independent fair bits. Call b=1 odd. Varying u on an odd pair leaves the ternary sum unchanged, whereas an even pair contributes 2u. For each complete tree path fix its matrix of parity queries. At fixed b its answers have the form Au+h(b), where each column of A is the XOR of the two corresponding original columns. Crucially A was specified for that path before revealing b.

For each fixed A, with probability at least 1−exp(−Ω(CR)) over b, at most 16CR even columns lie outside the span of the odd ones. Process columns in order. Whenever a column is outside the current odd span expose its independent fair odd bit. Every odd outcome increases rank, so there are at most CR such outcomes. An exceptional final set of more than 16CR even columns would force at most CR ones among the first 16CR such flips, padded with independent bits if the process stops. For their count J the probability is at most 2^(CR) E[2^(−J)] = 2^(CR)(3/4)^(16CR). Even after summing over 2^(CR) paths per tree and polynomially many trees, failure is exponentially rare.

Independently of needing that estimate, for every support of size at least δR there are at least LδR/4 even pairs there except on an exponentially rare event. For a fixed support of size t, the probability of fewer than Lt/4 evens is at most (2^(1/4)·3/4)^(Lt). Union over 2^R supports. Take L so large that this union decays exponentially and Lδ/4−16C≥8. Now freeze good b.

**Conditioning on a path.** Work with one tree and condition on any path of positive probability. This is exactly a consistent system Au=a. Take a basis of odd columns and call every even column in their span free. In the kernel of A, each such coordinate can be toggled independently with compensation on the odd basis. The compensating vectors together with their distinct free pivots span a direct summand. Condition on the remaining coordinates of a complementary summand in the uniform affine fiber. Thus all free bits remain independent and fair. The original bits are affine functions of them. The path and predicted word z are fixed. Ignore invalid or planted words. On the differing support at least 8R free pairs remain, and odd compensations have zero effect on the total. Freeze free bits outside this support.

Group the remaining free bits by twos, freezing a leftover. Each uniform two-bit pattern is a mixture of the fixed pattern 10 with probability 1/4 and the uniform three patterns 00,01,11 otherwise. Under the latter choice the contribution 2(u+v) runs bijectively through the trits. With exponentially high probability at least R groups use this choice, by the same fair-bit bound or direct binomial expansion. Freeze the mixture choices. All raw bits are now projections of one-hot trit indicators or their binary parities. This is AC⁰[2]. Test the recovery flag and equality to the fixed z. The certified last register determines the sum of all exposed independent trits after a constant subtraction. X36b applies uniformly, since there are at least R and at most LR trits. **Average** the bound over the fibers and paths. There is no exponential sum of X36b errors. Union only over the polynomial tree list.

**Cost and limits.** For the sparse linear codes of [PI-45](../../proofs/common-failures.md), use explicit input variables forced by unit signs and translate a bit by a guarded three-state one-hot recurrence. There are O(LR) variables and occurrences including fixed-width checks, hence O(L²R²) raw bits. The plant chooses its path independently of the formula and supplies the selected registers only, with datum assignments by projections. The coding and tree predictions are exterior parameters. Nothing adds advice to a native table. The all-planted union estimate is unchanged. This advances the rival case for output words with the specified prediction property. General AC⁰[2] selectors may use more than CR probes for this L. Choosing C after seeing L is invalid. The next test is whether local nonlinear preprocessing of individual pairs can be tolerated. In particular, freely exposing b **before** tree selection breaks the fixed-column estimate.

## G44c · Audit and reproduction

[G40b](cycle40.md) passes. Projection to every group is injective on the dual by full row rank. The sign expansion then has at most 2^(w/10) terms. The two generating series under geometric weights sum to 1/(1−st/q), giving the stated norm after deleting frequency zero. In the final quadratic inequality μ≤η/(1−1/|D|+η), the denominator is ≥1 below minimum distance because ε≥α^R>1/|D|. No assertion about arbitrary selector indicators follows. [G43b,c](cycle43.md) also pass for explicit lists selected **before** sampling. At fixed earlier lengths the all-planted union sees polynomially many list entries in each fragment. Rival guesses and evaluation terms are tested jointly without a union over all guesses. Reversing the list quantifier would allow a later single-entry circuit simply emitting the supplied solution.

X36b gives the full character proof. For the approximation step compare [Filmus, Theorem 6.1, p. 8](https://www.cs.toronto.edu/~yuvalf/Smolensky.pdf#page=8). Run the common controls with python3 -B verify.py --lean from atg. The following local Python 3 check gives 4096. It verifies fiber uniformity only.

```python
from itertools import product
from collections import Counter
n=0
for a in product(range(4),repeat=4):
 for b in product(range(2),repeat=4):
  span={0}
  for i in range(4):
   if b[i]: span|={s^a[i] for s in span}
  free=[i for i in range(4) if not b[i] and a[i] in span]
  counts=Counter()
  for x in range(16):
   t=0
   for i in range(4):
    if x>>i&1:t^=a[i]
   counts[t,tuple(x>>i&1 for i in free)]+=1
  for t in {k[0] for k in counts}:
   assert len({counts[t,z] for z in product(range(2),repeat=len(free))})==1
  n+=1
print(n)
```
