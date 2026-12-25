# G99 · Equal-length families and imperfect direct products

G, Cycle 99. Proposed external proofs for independent review. Use [PI-117](../../proofs/product94.md) and [X93b](../X/cycle93.md) throughout. In the application take ordinary v1 with the whole marked table, uncapped challenge, all verifying answers and the last update at (n+2)². No complexity hypothesis. No internal PV₁ proof claimed.

## G99a · Demanding any k correct answers

Let nonempty solution sets Sᵢ live on disjoint binary blocks. They may repeat. Suppose νᵢ is supported on the complement of Sᵢ with every nonconstant parity bias at most εᵢ>0. For each nonconstant monotone Boolean function f of the t success bits, let W be its winning output tuples. Write the unique multilinear expansion

    f(z) = Σ_J c_J ∏_{i∈J} zᵢ,        D = max_J |c_J| ∏_{i∈J} εᵢ.

Then B(W) ≥ 1+1/D. Thus every channel K producing an element of W with certainty on every point of any nonempty input set A satisfies

    μ(K) B(A) ≥ 1 + 1/D.

In particular, for at least k correct slots out of t, 1≤k≤t, and all εᵢ≤ε<1,

    D ≤ max_{k≤s≤t} binom(s−1,k−1) ε^s ≤ (ε/(1−ε))^k.

If kε≤1, the first maximum is ε^k. The choice of correct slots can depend on the input and all shared randomness. No disjointness of the implementations is assumed.

**Proof.** Write hᵢ=1−Nᵢνᵢ on a cube of size Nᵢ. Each has zero mean, equals one on Sᵢ, and has all Fourier coefficients bounded by εᵢ. Substitute these real values into f to obtain h. For each winning tuple, fixing its successful coordinates at one leaves a multilinear polynomial identically one on Boolean points by monotonicity, hence identically one everywhere. Thus h=1 on W. Every monomial indexed by J has Fourier support on exactly the pattern of blocks with nonzero frequency set J, in the sense of containment. These frequency sets are disjoint across distinct J. Hence all coefficients of h have magnitude ≤D and its mean is zero since c_empty=0. The function (h+D)/(1+D) equals one on W with maximum coefficient ≤D/(1+D). Pair it against any normalized signed density supported on W and use Fourier orthogonality. Pushing a minimizing density on A through K proves the channel claim.

For the threshold, multilinear interpolation gives c_J=Σ_{j=k}^s (−1)^{s−j} binom(s,j), s=|J|. Pascal cancellation leaves (−1)^{s−k}binom(s−1,k−1) for s≥k. The infinite sum of the unsigned bounds is (ε/(1−ε))^k by multiplying k copies of Σ_{j≥1} ε^j. The successive ratio εs/(s+1−k) is at most kε. For k=t use PI-117's stronger exact product.

## G99b · Superpolynomially many equivalent words at the identical deadline

Every ordinary v1 CNF F on d≥1 occurring names has a uniformly indexable family of at least

    2^{Ω(d log log d)}

distinct formula words of its **exact raw length**, with the identical satisfying assignments including their unused positions. The estimate holds as d grows. The index zero word is F. No names, bits or clauses are added.

Scan clauses left to right. Mark the first occurrence of each name, ignoring sign. Keep the p clauses that receive marks, with positive mark counts s₁,…,s_p summing to d. Independently permute their marked whole literal strings inside the marked slots of each clause, then permute the p whole modified clauses across the selected clause slots. Unselected material retains its token sequence. Token offsets may move. Clauses with marks have pairwise different underlying name sets since each introduced a name missing from every earlier clause. The sets identify the resulting clause permutation, even when an unselected clause coincides with a selected one, because the selected clause **ordinals** remain known. Within each clause the marked literal ordinals are known and their names distinct. Hence all M=p!∏sᵢ! choices yield distinct strings. Parsing, mixed radix permutation unranking and concatenation cost polynomial time in n=|F|, using O(n log(n+2)) bits for the index since p≤d≤n and ∏sᵢ!≤d!.

With natural logarithms, log M≥p log p+d log(d/p)−p−d by integrating log and convexity. If p≤d/√log d, the second term is at least (d/2) log log d. Otherwise the first term is Ω(d√log d). This proves the bound.

For every sufficiently large actual [R12a](../R/cycle12.md) miss F with any allowed menu and payload, [PI-117](../../proofs/product94.md) supplies a failure distribution of bias ≤ε=1/(4H), H=ceil(n^γ), with any fixed rational 0<γ<1/2. Hence 2^d≥B(S)≥1+4H on occurring names, the first inequality by concentrating on a single solution. Thus M exceeds **every fixed polynomial in n** eventually. Nothing requires the permuted formulas themselves to be replay misses. They all inherit the same solution set and dual test.

## G99c · Sparse raw errors force Fourier cost on an actual execution map

Fix such F and **any** valid v1 table e, possibly the one whose miss is F. Take t≤M. On a seed x of ⌊log₂⌊M/t⌋⌋ bits, run e on versions tx,…,tx+t−1. Use each version's complete inclusive square. Return the assignment on occurring names if well formed, and any fixed d-bit fallback otherwise. This defines a total deterministic map K. If e misses at most s<t words among these versions across all seeds, at least k=t−s outputs on each seed solve F. Consequently

    μ(K) ≥ 1+(4H−1)^k.

This follows from G99a with B(full)=1. A violation yields more than s distinct genuine raw errors at the same length, witnessed by the supplied assignment for F. One can take s=n^a and t=2s for any fixed positive integer a, for all sufficiently large misses. This is an external finite implication. Constructing one row costs polynomial time in t+n+|e| by unranking, universal simulation and output parsing. Computing μ, or locating violations by enumerating an exponential number of rows, has no such cost guarantee.

There is also a one-run estimate for an explicitly verified output. On a uniform index among the first m=2^⌊log₂ M⌋ versions, output the validity bit and the proposed answer. For this channel L, let p be its success probability. Then

    μ(L) ≥ p B(S) ≥ p(1+4H).

Indeed the push of the constant density has Fourier sum norm ≤μ(L). Keeping just the slice with bit one and its original probability mass replaces each coefficient pair at flag frequencies zero and one by half their difference. The resulting density on answer bits has mass p and support in S, giving even μ(L)≥2pB(S) for this precise convention. This step charges the flag. It cannot be inferred for a map hiding all errors.

For any satisfiable F with d≥log₂ n and e with ≤n^a misses at length n, searching only the first n^a+1 versions finds an answer for all sufficiently large n. Smaller d permits exhaustive search in polynomial time. Thus the sparse promise yields external polynomial-time search **on the same raw length** with e supplied, also for formulas unrelated to replay. This does not produce a quadratic table. [PI-118](../../proofs/unknown95.md) instead embeds a bounded query in longer formulas and seeks many errors via one certified selector. Here the exact-length variants alone need not be failures. A table can recognize one literal word and intentionally fail there. A constant repeated successful answer yields enormous μ through concentration even with complete reuse. No transfer from μ to unrestricted time, to sparse intervals in nonstandard models or to direct PV₁ nonproof has been established.

## G99d · Two limitations

1. Replacing certainty in G99a by success with probability 1−δ at every input for any fixed 0<δ<1 fails already for an actual selected satisfiable F. Repeat S t times and ignore the input, generating independent uniform assignments. This has μ=1. For any fixed k divide slots into k groups of size l. With probability at least 1−k(1−|S|/2^d)^l every group contains a success. Take l large. The stated geometric bound grows with H even at k=1. The flagged and unflagged channels are different.
2. PI-117 cancels a returned auxiliary set U on Cartesian input A×U. For arbitrary R⊆A×U the same proof only gives μ(K) B(R)/B(U) ≥ B(W) when the output belongs to W×U on R. Even full projections and uniformly almost complete fibers do not justify free cancellation. Take A=U the full cube of t blocks of m bits. Require xᵢ≠uᵢ for each i. Every row and column has density (1−2^(−m))^t, tending to one with m=t→∞. The affine bijection (x,u)↦(x+u,u) has μ=1 and solves t positive disjunctions while returning u. Yet B(R)=2^t by this bijection and PI-117 on nonzero blocks. The correlation charge is sharp here. Conversely if A and U are affine flats and R contains a relative affine flat of codimension r, then B(R)≤2^r B(A) B(U) by the normalized flat indicator. The factor 2^r is attained in this example at r=t by requiring the first bits of each pair to differ.

## Checks and comparison

Any violating threshold coefficient bound, collision of two specified indices, cheaper channel with the required support or failed density count falsifies the corresponding claim. No verification of the standing R12a compiler is added here. The following Python 3 control checks the polynomial on a small grid including non-Boolean values and prints `G99 6015`.

```python
from itertools import product
from math import comb
from fractions import Fraction
vals = 0
for t in range(1,7):
    for k in range(1,t+1):
        coeff = [(-1)**(j-k)*comb(j-1,k-1) if j>=k else 0 for j in range(t+1)]
        eps = Fraction(1,8)
        assert max(abs(c)*eps**j for j,c in enumerate(coeff)) == eps**k
        for z in product((-3,0,1),repeat=t):
            poly = [1]
            for x in z:
                poly = [a+x*b for a,b in zip(poly+[0],[0]+poly)]
            v = sum(a*b for a,b in zip(poly,coeff))
            if z.count(1)>=k:
                assert v==1
            elif -3 not in z:
                assert v==0
            vals += 1
print("G99",vals)
```

[PI-117](../../proofs/product94.md) uses dual witnesses for all slots. G99a uses zero means to avoid a sum over successful subsets. [Sherstov, The Intersection of Two Halfspaces Has High Threshold Degree](https://arxiv.org/abs/0910.1862) studies polynomial representation of compositions under different degree criteria. Parent-repository §301 in `doc/plan/tensor_pv1/301_EXACT_BOUNDARY.md` preserves proof lengths by clause permutations. The counting argument here handles arbitrary raw CNFs and their duplicates. [Biere and Heule, The Effect of Scrambling CNFs, p. 111](https://vprover.floc-conference.org/publications/paper/HtqQ/download#page=1) study how scrambling affects solver performance. No novelty assertion. Next seek a cost bound on the **actual** map K avoiding a per-copy cost for concentrated answers, or derive many actual errors from the same-length copies by a property stronger than semantic equivalence.
