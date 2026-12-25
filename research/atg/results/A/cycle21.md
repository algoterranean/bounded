# A21 · Shared banks, retained equations and density

**PI-23 review.** A. The affine version passes. This uses the [A19 stabilization proof](cycle19.md), [A20 hidden pointer construction](cycle20.md), [PI-14 generator](../../proofs/locality.md) and [PI-17–19 replay family](../../proofs/selector.md). The proof needs only the selector prefixes and allows an unrestricted external choice among them. All bounds refer to the original v1 syntax and clock.

Fix constant depth and polynomial size bounds and any desired constant d>0. There exist fixed B,C,c>0 such that for all large q and every 1≤K≤q^(1/100), write

    w=⌊log₂ q⌋,  H=(K+1)^6 w^B,  N=⌊c m²/(K² w^C)⌋.

There is a distribution of valid tables, prescribed before the candidates, on which **each** list of K such shallow prefixes has probability at least 2^(−m/w^d) of presenting no witnessed failure through N. The probability is over the indicated logical distribution. It is neither a claim about uniform valid programs nor one joint event for all lists. In particular one common defeating table exists per list. Failure of this claim would require lists violating that probability bound at unbounded sizes for every choice of constants and family. An external selector returning one of these prefixes and correct everywhere must exceed N there.

## Short layout and simultaneous event

Use the full-pointer version of A20. To reduce the number of overwritten bits, replace the per-node terminal word by a terminal **pointer** to the least exact-length matching candidate with a verifying answer. Follow that pointer at the end of the input and read its assignment from a shared pool with one bit per candidate and ordinal through H. A null terminal may reject. Only one extra chain is traversed. The same constant-depth comparisons as A19 suffice and the original f still determines all replacements. Thus there are O(KH) logical slots of at most ⌈log₂(K+1)⌉ bits, including child pointers. A chain endpoint supplies an entire pointer by one terminal jump. Keep copies for n and the maximum name M if needed, always sharing logical data.

Uniformly in K, H≤q^(.06+o(1)). Take W a power of two of order q^.70. The looser A20 state estimate O(H³+(K+1)(H+1)⁴ W(1+log* W)) is at most q^(.95+o(1))=o(q). Its expected list size per slot is at most q^(.08+o(1)) and the number of slots even in the looser version is at most q^(.13+o(1)). In the A20 amplification the NO probability after OR ⌈√W⌉ is ≤q^(−.27+o(1)), while the union of endpoint hits is ≤q^(.13+o(1)) W^(−1/4)=o(1). Hence the original combined short prefix survives the edits with probability 1−o(1), uniformly in K. The short clock remains O(n(1+log* W)) beyond the initial trie.

Draw original short data X. Independently draw a p-star restriction ρ on the long banks with uniform fixed bits, then fill its stars uniformly. Let u denote this uniform long vector. Fixing X makes all short endpoints constants. The edited table E′(X,u) is AC⁰ in u, including every copy and mirror, using the original short prefix f(X,u) to calculate the replacements in parallel. With T=w^b, b≥2, p=w^−A and U=⌈T/p⌉, choose A for the fixed composed circuit depth. By PI-16 criticality all original short bits and all edited candidate bits through 3N+1 have restricted decision trees of depth at most T except with probability o(1). There are polynomially many such bits. No bare permutation endpoint is computed by these circuits.

## One bank per dyadic scale

For each n in (H,N] use t equal to the least power of two ≥⌈√n⌉. Then √n≤t<2√n. Let g_t=⌈C₀t⌉ bits per candidate and ℓ=2w+4. Choose the generator parameters

    r_t=⌈K g_t/ℓ⌉,  l_t=C₂ K U ⌈C₀(H+t)/ℓ⌉,  S_t=64ℓ l_t.

Use the PI-14 generator G_t with r_t field coefficients and l_t evaluation points. Its transpose applied to the scale's S_t independent logical bits has K prescribed, fixed-offset disjoint blocks of length g_t and a possible unused tail. Each nonzero codeword has weight ≥S_t/8. The number of evaluation points is below 2^ℓ by the total space estimate below. Except with probability o(1), simultaneously over scales, every nonzero codeword retains at least pS_t/16 stars. Indeed the failure bound per word is exp(−Ω(pS_t)), there are 2^O(Kt) words, and pS_t=Ω(C₂ KT(H+t)). This event is unconditional on the short edits.

By addition of failure probabilities, for 1−o(1) of (X,ρ) both the decision-tree and rank events hold and **some** filling leaves the short prefix unchanged. Pick such a filling and pin the corresponding original and edited paths through 3H+1 for all candidates. This fixes the short replacements and ensures all short verifying presentations are handled. The flag test costs nothing further.

## Affine invariant

Maintain just the original restriction, accumulated coordinate pins, and equations prescribing the already selected blocks of G_tᵀu_t. The feasible set is a nonempty product of affine sets over the scales. Although selecting a path may depend on many banks, retaining its queried coordinates at their actual values imposes only separate bit constraints. There is no equation coupling different banks. Never freeze an entire used bank.

1. Minimize n over all feasible fillings and unprocessed candidates presenting a **verifying** pair with H<n≤N. If there is none, finish. At that length choose one such candidate and minimize its descending long-run vector among its verifying presentations. This is an external existence choice, without any efficiency premise.
2. Pin the delimiter, guard and assignment paths as in A19. Since the minimizer was feasible, even pins in previously used banks are consistent with all retained equations. Every later verifying presentation in the range for this candidate has the chosen n and the same long-run multiset. Its required assignment agrees on the protected indices and hence is served by the chosen gap stream truncated to the actual M. A presentation that ceases to verify is harmless.
3. The global minima cannot decrease. Through this stage the total number of additional coordinate pins is O(KT(H+t)), including short pins. Take C₂ large enough that this is strictly less than pS_t/16. On the remaining coordinates of the **current** scale, before imposing any block equations, the full transpose has row rank r_tℓ. Otherwise a nonzero codeword would vanish there. Thus after accounting for the fixed-bit contribution, every full output vector is attainable. In particular choose a vector containing all earlier prescribed blocks on this scale and the new gap stream padded in the current candidate's block. There is no conflict because the candidate has not been processed before. Retain only the new block equations. Other scales can keep the minimizer's values. The new feasible set remains nonempty.
4. Remove the candidate. Subsequent pins might destroy unused rank in an older scale, but they cannot destroy existing constraints because each is taken at a feasible point. At termination every feasible filling defeats all candidates by the same reasoning as A19.

This avoids counting affine constraints as erased coordinates. In particular one must not first restrict to the kernel of old blocks and then assume the entire transpose still has full rank there.

## Space and clock

There are O(w) scales and ∑t=O(√N). Thus

    ∑S_t=O(KU(wH+√N))=O(q^(.07+o(1)) + m w^(A+b−C/2)).

Choose C/2>A+b+d+3. Rounded address trees with one leaf per Θ(w) payload bits use o(q) states in total, including power-of-two rounding. Use one pair of address tree and suffix dictionary per scale and **reuse** it across candidate blocks. The O(w) dictionaries each cost O(2^(w/3)) states. Keep the block ordinal, counter and offset in O(w) scratch bits, with a fixed dictionary return phase. One coefficient is located by its block bit index and computed directly by the PI-14 column calculation. Traversing all previous blocks for each coefficient is unnecessary. Each attempt reads g_t=O(t) coefficient bits, at O(l_t poly(w)) time per bit, and verifies and clears its bounded tentative answer. The same guard on malformed streams as in A19 is necessary. Including all K trials, time divided by n² is

    O(K log(n+2)/n + K² U w^e (H+t)t/n²)
    = O(K log(n+2)/n + K² U w^e/√H) = o(1)

for a fixed arithmetic overhead degree e and B>2(A+b+e+2). The last estimate is uniform since K²/(K+1)³≤1. The threshold scan occurs only above H. The R12a irregular region still fits for large q. Replay on n>N gives the worst-case full-output time Ω(m⁴/(K⁴ w^(2C+2) log w)) for a fixed fresh sequential implementation of any everywhere-correct selector choosing among these prefixes.

## Density calculation

For each good (X,ρ), choose one final affine set by the preceding construction. Relative to the original star coordinates its codimension is at most

    D=O(KT(H+√N)),

since the paths have this total size and each of at most K prescribed output blocks adds O(√N) linear equations. Uniformly filling the stars therefore lands in a successful set with probability ≥2^−D. Average over (X,ρ) *before* discarding the random restriction. The unconditional original vectors (X,u) are uniform in the logical product space. With probability ≥(1−o(1))2^−D, the **edited** table defeats the list.

The map to edited logical data leaves all permutations and all long bits intact. Hence the changed locations are known from the image, independently of the original overwritten contents. There are at most O(KH log(K+2)) overwritten bits, so the number of preimages is at most two to that power, even when changes depend on the entire original vector. Equal weight of the logical points now gives ordinary miss probability ≥(1−o(1))·2^−O(KT(H+√N)). The exponent is O(q^(.07+o(1))+m w^(b−C/2))=o(m/w^d), as claimed. The looser trie with KH² terminal bits gives the same final density because KH² log(K+2)≤q^(.13+o(1)).

The result is a positive, potentially very small, measure for every fixed list. It does not imply a constant-density lower bound, a simultaneous lower bound for every list on one code, or an exclusion of unrestricted polynomial-time selectors.
