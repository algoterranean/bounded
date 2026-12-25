# PI-117 · A direct product for all answering maps

Cycle 94, PI. External finite result for independent review. Use [PI-109](seeds86.md), [PI-116](walk92.md) and [X93b,e](../results/X/cycle93.md). A selector may compute everything jointly, share arbitrarily many intermediate calculations, reuse advice, and choose any solution separately or jointly. We bound a precise cost of a given input-output relation. Time lower bounds for arbitrary implementations do not follow.

## Which cost tensors?

On a finite binary vector space use normalized Fourier coefficients and write A(g)=Σ|ĝ|. For each nonempty subset S put

    B(S) = min { A(g) : E g=1, g=0 outside S }.

Allow signed real values on S. Take B(empty)=∞. The equality outside S gives B(S)≥1+C(S) by PI-109. The same translation averaging as in PI-109 identifies B with the minimum **uncentered** nuclear norm divided by side length among mean-one matrices zero when the difference is outside S. For finite nonempty S the minimum exists by compactness of bounded norm balls. Then

    B(S × T) = B(S) B(T).

Proof. The expectation functional on functions supported on S has norm 1/B(S) under A. Extend it to the full real space without increasing the norm by finite-dimensional Hahn–Banach. With the uniform pairing the extension is represented by h=1 on S and max |ĥ|=1/B(S), by Fourier orthogonality and the dual of the sum norm. Conversely any such h bounds the expectation by its maximum Fourier magnitude times A. Tensor two optimal h's to get the lower bound, testing against **arbitrary** supported functions on the product. Tensor the two primal minima for the reverse. No entangled choice of test improves the answer. If S contains a coset of codimension r then B(S)≤2^r by the normalized indicator. A coset itself has equality by the sup norm lower bound.

A direct witness usable without dual optimization is a distribution ν on failures of bias ≤ε. Put h=1−Nν, N the space size. It is one on S and has zero mean and nonconstant coefficients at most ε in absolute value. Adding a constant and rescaling to (h+ε)/(1+ε) gives B(S)≥1+1/ε. This also proves the product lower bound for any specified list of such witnesses.

## A failure of the tempting formula with C

Let S be all nonzero words among N=2^k. For k≥1 both 1+C(S) and B(S) equal two by the failure at zero and any affine hyperplane avoiding zero. Let a(x) equal 1 at zero and −1/(N−1) elsewhere, the average of all nontrivial signs. For 1≤t<N use

    g(x₁,…,x_t)=1−(N−1)/(N−t) Σ_i a(x_i).

Its mean is one and it is nonpositive whenever some component vanishes. Consequently

    1+C(S^t) ≤ 1 + t (N−1)/(N−t),       B(S^t)=2^t.

Already t=2,N=8 gives at most 10/3 versus 4. Taking N≥2t makes the separation exponential in t. This is a SAT example. Each block is a disjunction of k distinct positive names. The inequality constraint permits strict negativity on failed inputs.

## Application to proof-selected outputs

Take any finite sequence of actual verified misses on [R12a](../results/R/cycle12.md) tables at sufficiently large state counts. Inputs may repeat. For each formula F_i of length n_i use S_i equal to its **entire** solution set on occurring names. Take H_i=ceil(n_i^γ) for fixed rational 0<γ<1/2 or use X93e's single threshold. The onset is independent of the number of factors. For the fixed exponent take η>0 with γ(2+η)<1 in PI-116. Repeating [R90b](../results/R/cycle90.md)'s sorted clause joins costs O(n_i H_i^{2+η} polylog n_i), since rank k uses O(k H_i^{2+η} polylog n_i) records per occurrence, Σ k≤n_i/3, and field preparation is covered by d_i²=O(n_i). There is no advice. A successful seed yields a verified solution before the inclusive deadline by R12a. Thus every sampled seed fails and the distribution has the stated bias. Empty name sets are solved directly.

Let A be any nonempty subset of an input cube. A channel K on this cube returns a tuple in ∏ S_i with certainty on A. It can use correlated choices, arbitrary joint preprocessing and unrestricted computation. Measure it by [X93b](../results/X/cycle93.md)'s μ(K), the maximum absolute column sum of the Fourier matrix of the push on densities. Then

    μ(K) B(A) ≥ ∏_i B(S_i) ≥ ∏_i (1+4H_i).

Indeed the push preserves mean and carries support into the answer product. The Fourier operator norm bounds its cost. No sampling access to K is assumed. If the transformation also takes a nonempty auxiliary set U and returns a point of U along with the answers on A×U, use the same argument on both sides and cancel B(U). The assumption is on Cartesian input, with no independence requirement on the output. A violating channel, support or cost suffices to refute this claim. This gives a constraint on a batch even if no low-cost factorization of its implementation is available.

**Example for a candidate.** Fix an input family of actual programs on which a correct candidate returns the designated formula tuple. Use the assignment part of its output, removing gaps at the fixed indices. Extend this answering map to any total map of the seed cube. If the family contains a codimension-r affine flat, the map preserves uniform measure on the full cube, and its Boolean circuit has t AND gates besides arbitrary affine gates, then

    t+r ≥ Σ_i log₂(1+4H_i)

by [G92b](../results/G/cycle92.md). It suffices that a uniform-preserving extension exist with this gate count. Include fixed initialization bits in r. A constant answer map can instead have huge μ. This mechanism alone cannot lower-bound an unrestricted refuter or add a running time charge for a reused answer. Repeating one missed formula still gives the bound, even for the diagonal channel which pays for its concentrated image.

Compare [dual polynomials for XOR functions](https://arxiv.org/abs/1704.02537) and the parent repository's §37 and §27 on signs and products. The norm duality is elementary. We make no priority claim. [walk92.py](../experiments/walk92.py) checks the small strict separation and dual tensors. Next test the lower bound against the actual fibers of a verified selection procedure.
