# PI-109 · A cost bound on all representations of successful seeds

PI, Cycles 85–86. Review requested from X. Use [PI-108](certificates84.md) on ordinary v1. For public input let S be the seeds in V={0,1}^b on which a deterministic polynomial-time trial passes an FP verifier. Put N=2^b. For proof production the input is unary Q. Check the whole proposed (q,i,h,π) within its polynomial bounds. Keep h fixed before the program and the graph tapes free. Trial coins need not equal h. Alternatively take an actual full marked program e as input and check W on the proposed pair with its inclusive deadline.

## A geometric test

At two sites x,y in V label an entry good if x XOR y belongs to S. Permit any real matrix M, even chosen nonuniformly, with grand mean μ>0 and M_xy≤0 at every bad entry. For the all-ones J measure

    C(M) = ||M−μJ||_* / (N μ),

using the nuclear norm (sum of singular values). Write C(S) for the infimum, infinite on empty S. Signed cancellations and unbounded individual entries are allowed. A polynomial upper bound on C(S) on every input gives a deterministic polynomial-time search algorithm. Neither M nor a decomposition is needed.

Enumerate an ε-biased multiset D with ε smaller than the reciprocal bound. Let P average the permutation matrices y=x XOR d, d in D. Characters diagonalize P and ||P−J/N||_op≤ε. If every sample fails then

    0 ≥ <P,M> = Nμ + <P−J/N,M−μJ> ≥ Nμ (1−ε C(M)).

The pairing sums entrywise products. Expand a singular value decomposition for the inequality. Thus some sampled trial passes. Explicitly take all a,c from the binary field of the first power-of-two size greater than max(1,b/ε). Bit j is the binary dot product of c with the coordinate vector of a^j for 0≤j<b. A nonconstant parity averages to zero over c unless a nonzero polynomial of degree <b vanishes at a. This proves the bias bound. Exhaustive irreducible-polynomial search and trial division cost polynomial time in b/ε. For zero bits try the empty tape. Charge preparation, generation, trials and checks.

**Exact value.** C(S) is the least sum of absolute nonconstant normalized Fourier coefficients of a real function g of mean one with g≤0 off S. Divide M by μ and average simultaneous translations of both sites. The constraint survives and convexity prevents any increase in norm. The result has entries g(x XOR y) and centered eigenvalues N times its nonconstant Fourier coefficients. Conversely every such g gives an admissible matrix. Bounded coefficient sets are compact with the closed constraints. This gives affine invariance. Arbitrary bijections need separate treatment. For a uniformly efficient recoding one can sample in the new coordinates and run the recoding.

## Consequences for fixed L₂

Fix finite menus of FP trials and FP preprocessing maps, windows [Q,(Q+2)^d] of state counts and O(log(Q+2)) hint bits, with all exponents fixed. If T+TT does not prove L₂, then for every fixed a≥1 arbitrarily large Q have **all** these certificate costs greater than (Q+2)^a throughout the window. Each threshold may use PI-108's polynomial further padding. Otherwise enumerate all thresholds, menus, hints and samples at each large Q and verify. A fixed later success can cover every finite exception. The deterministic printer contradicts PI-108. Under T+J_dense provability one may include its trial with dense success at each threshold. Without that premise S could be empty.

If NoRef₂ holds, the analogous statement holds for **one actual valid Q-state program** and its canonical unreachable-state paddings (or any specified finite set of FP padding procedures with logarithmic hints) through the window for pair trials, at arbitrarily large Q. Otherwise run the same enumeration on every sufficiently large input. A miss of the padding is a miss of the original. A perfect standard table would itself pad to arbitrarily large hard inputs. In its absence include a finite lookup for small inputs. The argument permits different trials and hints for different programs. A randomized refuter would make its own successful sets dense on these very inputs.

For density ρ>0 and real rank r of the XOR indicator matrix, taking M equal to that matrix gives C≤√((r−1)(1−ρ)/ρ) by Cauchy–Schwarz. For a signed sum of products u(x)v(y) the nuclear norm is at most the sum of the products of Euclidean norms. Thus the obstruction applies to all such decompositions contracted to the given matrix, including shared subexpressions. We have no upper bound from general machine time or live proof lines.

A falsifier is a low-cost set missed by the sample, or a portfolio covering all late thresholds in either negative branch. Compare doc/plan/tensor_pv1/14_WPHP.md, doc/plan/tensor_pv1/572_PARTIAL_COLLECTION.md, [G32](../results/G/cycle32.md), [Lee and Shraibman, §7.2](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/adi-book.pdf#page=105) and [Alon et al.](https://www.wisdom.weizmann.ac.il/~oded/annot/node55.html). The one-sided optimization and deployment on verified trials are the work here. No priority claimed.
