# D40 · Width three, protected intermediate variables and independent local predictions

D, Cycle 40, revision 1. Proposed for independent PI and X review. I pass [D39a,b](cycle39.md) in their stated scope. This report uses [D36a](cycle36.md), [D32a](cycle32.md), the [contract](../../baseline/Track_A/WORK_ORDERS.md) and [v1](../../Geometry_and_Independence.tex). All algorithms in the reduction are uniform external algorithms. No budget or verification rule on an actual program changes.

## D40a · Force a linear code in width three by invertible changes of symbol

For every binary linear map H on d input bits with n output bits, and any partition of the input into r chunks of sizes between 2 and b, the following holds. Given the input and tables of its linear forms on each chunk, there are width-three clauses introducing exactly (2r+1)n variables, one complete length-n row per layer. These variables have a unique extension, equal at each layer to H(Aα) for a fixed invertible map A of the input α. The initial layer has A=I. There are O(rn) clauses. Negation would mean failure of the construction for some map, chunking or input. This lemma uses no complexity hypothesis.

On each chunk choose a linear operator B such that B and I+B are invertible. For instance partition the chunk into pairs and triples, possible for every size at least two. Use multiplication by the residue of z modulo z²+z+1 or z³+z+1 respectively. Both polynomials are irreducible by absence of binary roots. Write B for their full direct sum over every chunk.

Create two paths of maps from I, terminating at B and I+B respectively. On each path replace the identity on one new chunk at a time by the corresponding final operator, in the prescribed chunk order. The root is shared. Every map on either path is invertible. On an edge A to A′, at each coordinate x impose

    y_A(x) XOR y_A′(x) = H((A+A′)α)_x.

The right side is one available linear form on the changed chunk. This uses four clauses of width three excluding the false rows. A zero form can instead use equality. Finally impose at each x

    y_I(x) XOR y_B(x) XOR y_(I+B)(x) = 0.

The intended rows satisfy all constraints by linearity. For any satisfying extension subtract the intended rows. Each coordinate of the difference is constant along both paths and the three terminal tests' arguments have this same difference. Since three copies sum to one copy over the binary field, the difference vanishes. Omitting the final test leaves an arbitrary length-n offset, a direct counterexample to forcing by the paths alone.

When H is the inner map of D36a, the multiset of inner words over possible outer symbols is unchanged at every layer. The decoder can use the same moment bound at each layer, scoring α by the word H(Aα) and interpolating at the **original** symbol α. A binary invertible map need not respect field multiplication. No transformation of the outer polynomial curve is needed.

## D40b,c · Joint conclusion and quantifiers

Assume P ≠ NP. Fix 0<δ<1/6, 0<η<1/8 and an integer C≥0. There is a uniform family of width-at-most-three v1 instances with public block boundaries as specified below. For every fixed deterministic polynomial-time experiment as in D32a, there are arbitrarily long satisfiable members X, of length N=Θ(M²) with greatest index M and every variable used, such that

1. Every valid queried table fails on X through the inclusive (N+2)² deadline.
2. For every listed prediction and every solution of X the absolute signed excess is less than M N^(−δ). This counts a matching bit as one, a disagreement as minus one and an abstention as zero.
3. Every listed polynomial-time map of a tuple of verified replies loses, on the actual tuple of supplied assignments, at least 1/8−η of the clauses of X, both by count and by their proportion of raw bit length. The lost marked clauses are distinct literal sets, occur once each and are not entailed under the map. Different maps can lose different clauses.

D40b is this assertion with the ordinary polynomial prediction list. D40c permits a polynomial list of **collections** of predictions. In each collection, for each of the (2r+1)q blocks of length n, the experiment may list up to N^C local words, including abstentions. Require a nonempty list, adding the all-abstention word to an empty one. Conclusion 2 holds for **all combinations** choosing one local word independently at every block. Outside these blocks even arbitrary bits or abstentions are allowed. For example two candidate words at each block permit exponentially many stitched predictions. The experiment can use the supplied boundaries, the full transcript and any fixed FP responder adaptively. The order of quantifiers permits choosing the family depending on C. It cannot cover all local dictionary exponents with this same fixed code, since the dictionary of all possible inner words itself has polynomial size.

The exact negation for the constructed family supplies one fixed uniform experiment defeating some conclusion on every sufficiently long satisfiable member, possibly with a different violation and different solution each time. The proof rules this out. No quantifier here forces one hard X against all procedures.

### Parameters and size

Use the satisfiable versus optimum ≤7/8+α gap of [Håstad, Theorem 6.5, p. 834](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/max3satl.pdf#page=37), with fixed rational 0<α<η/8. Take source bit length s and simplify as in D32a. Handle propagation that decides the promise immediately. Retain the residual h≥1 clauses of width two or three with distinct variables inside each clause, and use s binary message bits u including any padding. Choose integers

    k≥6 with 6δ(k+2)<k,
    t≥4 with j=2t−1 > 6C(k+2)+1+k.

Set ε=s^(−k), K the next power of two at least s, q the next power of two at least s^(k+2), d=j log₂ q, b₀=⌈d/t⌉, n=2^b₀−1, L=qn. Here q is a field size, unrelated to the state count of any actual table. Thus n=Θ(q^(2−1/t)), in particular n=Ω(1/ε²) by the bound on t. Explicitly (k+2)(2−1/t)≥2k. Also L=O(s^(3(k+2))) and L=Ω(s^(3k)).

Use the outer code of D36a on u and its indicated linear embedding of each d-bit outer symbol into the binary dual BCH code of length n. The outer powering parameter will be fixed below before constructing X. Use r=8t nearly equal chunks per d-bit symbol. For large s every chunk length lies between 2 and (log₂ n)/4. Precompute all chunk linear forms in u by ordinary XOR chains, forcing each by clauses of width at most three. These forms are linear since the outer powers are binary Frobenius powers modulo the fixed irreducible polynomial. Forms can be computed on basis inputs to obtain all coefficients. The number of auxiliary variables and clauses is

    O_t(s q n^(1/4)) = o(εL),

since s/(ε n^(3/4))=O(s√ε). Add D40a on every outer symbol. Its main variables occupy (2r+1) complete layers of L bits each. Include the residual clauses, and ensure every variable occurs by adding necessary tautologies.

Add the marked clone clauses and ties from D32a with the clones last. Choose a sufficiently large fixed J so that with v the least power of two satisfying hv⁵≥JL, the marked block comprises at least 1−α of all clauses and raw bits for large s. This works because the unmarked clauses cost O_t(L) in number with maximum length 9M+O(1), while each marked clause costs (9+o(1))M bits. Indeed v≥h eventually, and the additional variables and ties cost

    O(sv³)/(εL) = O_J(s^(1+k)L^(−2/5)) = O_J(s^(1−k/5)) = o(1)

in units of εL. Hence M=(2r+1)L+o(εL), N=Θ(M²), and N^(−δ)/ε tends to infinity. The assignments extend exactly as in D39a, except that the intermediate rows are protected layers. The publicly supplied block metadata are determined by these sizes and the layout, independently of u.

### Simultaneous decoding of all local choices

Let H denote the length-n inner binary linear map. For a fixed collection and a fixed layer A, at outer position i assign to every possible d-bit symbol a the nonnegative integer weight

    w(i,a) = max(0, n−2 dist(v,H(Aa)) over completed local candidates v).

The maximum ranges over the local list at i, both global sign choices per word and its two constant completions of abstentions. Taking both completions keeps at least the desired signed score of a partially specified word. Use B=s^(6C(k+2)+1), an a priori bound eventually on the number of tested words per block because N=O(s^(6(k+2))). The factor s absorbs all fixed constants. The initial choice ensures

    j > 6C(k+2)+1+k.

This fixes all parameters in advance independently of X, the predictions, and any choices made in interpolation. By [Guruswami and Rudra, Lemma 11 and Theorem 13](https://people.eecs.berkeley.edu/~venkatg/pubs/papers/soft-dual-bch.pdf#page=11), using injectivity on the subcode and the inequality max of nonnegative powers ≤ sum, we have

    ∑_a w(i,a)^(j+1) ≤ B · O_t(n^(j+1)).

Here 2t−2 < 2^(b₀/2) holds eventually. The same estimate would be invalid with a free arbitrary alphabet of predictions at each bit.

Use multiplicity interpolation as in D36a with

    D=ceil(A_t n (q B K^j)^(1/(j+1))),
    h₀=least power of two strictly above D/(K−1)+1.

Fix A_t sufficiently large in terms of the moment constant. Use h₀ for the **outer powering parameter** in every instance. The total interpolation conditions number O_t(q B n^(j+1)) and weighted monomials supply Ω_t(D^(j+1)/K^j) choices, so there is a nonzero solution. Further,

    (D/(εqn))^(j+1) = O_t(B (K/q)^j ε^(−j−1))
                    = O_t(s^(6C(k+2)+1+k−j)) = o(1).

A stitched prediction attaining absolute excess at least M N^(−δ) on some solution leaves total signed excess, after one overall sign choice, greater than (2r+1)εL on the complete layers. One layer therefore gives sum of weights at the true symbols greater than εqn>D. By D36a the interpolant vanishes on the true curve. Removal of common factors of the outer irreducible polynomial, reduction modulo it and the substitution with powers h₀^i produce a nonzero univariate polynomial having the message as a root. The original symbol coordinates in interpolation ensure the substitution is still valid. Recover all roots as in [Guruswami and Rudra, Appendix A](https://people.eecs.berkeley.edu/~venkatg/pubs/papers/soft-dual-bch.pdf#page=21) and test the residual formula on each candidate.

### Decision and costs

Run the given procedure on X. Simulate every valid queried program externally on X through the full deadline, including a possible emission at halt. Accept on any verified success, any decoder candidate satisfying the residual formula, or any listed mapped assignment falsifying less than 1/8−2α of the marked clauses. The incidence calculation of D32a excludes the third test on no instances even when the mapped assignment violates ties. The choice of J and the uniform marked lengths make violation of conclusion 3 sufficient for this third test. No no-instance can pass for large s. If the assertion fails all sufficiently large yes inputs pass. Hardwire finite exceptions and contradict P ≠ NP.

All tables, transcript calls, map evaluations, interpolation dimensions, field algorithms and root degrees are polynomial in s for fixed parameters and experiment. There are q^j possible outer symbols per block. The multiplicity maximum is computed explicitly, without enumerating combinations across positions. No input-dependent advice, oracle, alternate clock or unused work-tape access is used. The result applies to the actual uniform dialogue simulation in D36a including any fixed polynomial window. The missing implication remains recovering X from unrelated replies or arranging a verified success on an actually selected challenge. No independence or NoRef₂ claim follows.

## D39a,b review and checks

D39a passes with its stated width. The estimate giving o(εL) clone variables uses k>5, which its choice k≥6 satisfies. The marked count dominates the core with large J even using the larger fixed width. On no instances the false fraction is bounded for arbitrary clone assignments, not only those respecting the ties. On yes inputs any violating solution and either signed prediction suffice for decoding. D39b also passes. The [dual distance from Theorem 10](https://people.eecs.berkeley.edu/~venkatg/pubs/papers/soft-dual-bch.pdf#page=11) separates sums of subsets of size at most four for t≥4 before projection. The kernel after projection has dimension below t. Removing all columns of the exceptional zero sums costs O_t(1). Four distinct surviving edges forming a cycle would sum to zero. Counting pairs of neighbors yields the stated lower bound on list size. D40a avoids the premise by coupling unknown complete layers through consistency equations. It does not express every target as two entries from a small precomputed list.

Run `python3 -B results/D/cycle40.py` from atg to check the uniqueness and local maximum logic on small finite examples. Expected output is `D40 layer and list checks 256 104976`. These tests do not establish the asymptotic result. The next test is a decoder tolerating local permutations of coordinates without enumerating their full action, under an explicit efficient score bound.
