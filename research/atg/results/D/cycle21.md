# D21 · Independent audit of PI-23, shared dyadic banks

D, revision 1. The affine-set simplification passes. There is **no need to freeze any whole bank**. This improves the accounting of [D19](cycle19.md) and [D20](cycle20.md). The ingredients are [PI-14](../../proofs/locality.md), [PI-16](../../proofs/criticality.md) and the short argument of [X14](../X/cycle14.md) with the whole child destination and masks of D20. The result concerns the ordinary v1 verifier and the length cap below.

## Quantifiers and parameters

Fix the depth and polynomial size exponent for the AC⁰ candidate prefixes. Uniformly for all sufficiently large q and integers 1≤K≤q^0.01, write w=⌊log₂ q⌋, m=m(q),

    H=(K+1)^6 w^B,    N=⌊m²/(K² w^C)⌋,    T=⌈w²⌉,    p=w^(−A),    U=⌈T/p⌉.

Choose A for the composed depth as in D20, B sufficiently large for the native time below and C>2(A+2). The construction may depend on q,K and the bounds, before seeing any candidate. Every list of K such 3N+1-bit candidates leaves some valid table uncovered even with an arbitrary switch and no promise on unselected outputs. A falsifier would give full coverage at unbounded sizes for some allowed K and fixed bounds against each such parameter choice. In fact the original law gives an error floor of 2^(−o(m)) for every such list. This last expression is a lower bound, not a typical-input failure assertion.

The estimates are uniform. We have H≤q^(0.06+o(1)), H<N and K³H³ poly(w)/W≤q^(−0.29+o(1)) for W the largest power of two ≤√q. Thus the joint short-edit exception in D20 is o(1). Physical control and terminal copies fit by H³ K W(K+log* W)=o(q). The whole b-bit child word, b=⌈log₂(K+1)⌉, selects a destination in one transition. The response tested for short stability is the full tuple of short prefixes. No candidate validity assumption enters this test.

## One simultaneous image at each scale

For H<n≤N let t be the next power of two at least ⌈√n⌉. In particular √n≤t<2√n, even at a boundary. Use one common bank per t, disjoint between different scales. Its transpose output contains K blocks of ⌈C₀t⌉ bits, plus at most ℓ−1 unused bits to round up to whole field symbols, ℓ=2w+4. Here C₀ is sufficient for the PI-14 gap stream, including zero padding. Take

    P_t=⌈K⌈C₀t⌉/ℓ⌉,    l_t=⌈C₁KU(H+t)/ℓ⌉,    S_t=64ℓl_t.

The PI-14 evaluation and inner code give a binary generator with P_tℓ columns and S_t rows, minimum nonzero weight ≥S_t/8, since l_t≥2P_t and l_t<2^ℓ. All K blocks are simultaneous coordinates of this **one** output. Each scale uses the same block layout for every n assigned to it. The sum of lengths is O(KU(wH+√N))=o(m), since K H≤q^(0.07+o(1)) and K U√N≤m w^(A+2−C/2) up to a constant. There are O(w) scales. Rounding each array to a power-of-two address tree costs O(1+S_t/w) states, and even separate suffix dictionaries take O(w·2^⌊w/3⌋) states. Their aligned intervals, boot and fixed field tables fit.

At a given n the controller computes only its scale. For each of O(Kt) output bits iterate through the evaluation groups. A column contribution uses one field power with the exponent determined by the column index, so repeated squaring takes poly(w) steps. There is no additional factor for iterating through all coefficients inside a column. Even a scan of the retained stream per produced bit takes O((Kt)²) in total. Thus a sufficient time bound, including verifying the K proposals independently, is

    O(K² U √n (H+√n) poly(w) + K n log(n+2)).

Dividing its first term by n² gives O(K² U poly(w)/√H)=o(1), uniformly for K≥1 once B is large. The second ratio is o(1) since n>H and log(n+2)=O(w). Block boundaries must be fixed, so a malformed earlier payload cannot consume a later block. Bound the decoded length by the actual maximum, cap overlong gaps and stop a rejected parse at its own block boundary. Buffer and verify before actual output as in D19.

## Restriction and affine induction

Fix the original short parameters σ. The physical table after all edits is AC⁰ in long coordinates since all endpoint addresses are then constants and all replacement values refer to original outputs. Restrict all long coordinates jointly. Use the decision-tree event for the original and edited candidate bits and any flags and the support event for all banks. At scale t the number of nonzero generator words is ≤exp(O(Kt)), while pS_t≥Ω(C₁KT(H+t)). The lower-tail estimate and union bound of PI-16 therefore still apply. The bound is uniform for the fixed short data. Average over short data and fill the stars by independent uniform bits. By addition of failure probabilities, a 1−o(1) fraction of pairs (σ,restriction) admit a stable completion and meet the simultaneous tree and support estimates. We are not conditioning on stable data and assuming the stars are still independent.

Fix such a pair. The ambient coordinate space is all star fillings. Pin paths at one stable completion for both original and edited short prefixes, spending O(KTH) coordinate equations. Every eligible short candidate is now covered. Original targets are fixed, so later edits of the long bits do not change the short overwrite values. The following three kinds of equations suffice to maintain a nonempty affine subset.

* initial coordinate pins,
* further coordinate pins from decision paths,
* one transpose block equality per treated candidate.

At each step take the shortest eligible long output among untreated candidates over the entire current feasible subset. Eligibility is V on the parsed pair, ignoring trailing garbage. Stop if there is none. At its length n and for the chosen candidate choose a feasible point with least descending long-run vector, using the PI-14 threshold ⌈√n⌉. Record the delimiter, guard and assignment paths **at this feasible point** as coordinate pins. This preserves feasibility of every previous block equation, including equations in other banks. The full decision trees were obtained on the initial restriction, so no new restriction theorem on an affine space is being invoked.

Later comparisons are among a subset of the eligible completions originally considered. Hence the old minimum and the delimiter force exactly n whenever this candidate is again eligible and long. It uses the same scale. The guards and the lexicographic minimum prove the PI-14 truncation property, whether or not the candidate temporarily becomes invalid. Other candidates may change arbitrarily. Stage minima cannot decrease as both the untreated list and the feasible set shrink.

To set the new block, consider the **ambient stars with coordinate pins removed** in the current bank. Do not subtract old block equations first. At most O(KT(H+√n)) stars in total have been pinned through this step, by the monotone lengths. The support lower bound pS_t/16 exceeds this quantity for sufficiently large C₁. Thus every nonzero generator vector still meets an unpinned coordinate. The transpose on these coordinates maps onto its entire P_tℓ-bit output, even after translating by all assigned coordinate contributions. Prescribe earlier blocks at this scale to their old values, the new candidate's distinct block to the desired padded payload, and other coordinates arbitrarily. This proves consistency of adding the new equality. Use the feasible point unchanged on every other scale. Only the new block equation is retained. No assumption that all unpinned coordinates are independent *under the old equations* is needed. An arbitrary point from the resulting feasible subset suffices for the next step.

After ≤K steps all candidates are either covered when eligible or cannot be eligible in the remaining domain. A previously verified alternative may be emitted before the stored proposal for a given candidate. Acceptance of any satisfying assignment is sufficient.

## Probability accounting

The final feasible affine set has codimension at most

    O(KTH) + ∑ O(T√n_i) + ∑ O(t_i) = O(KT(H+√N))

in the initial star space. The first sum charges paths, the second only the block equations actually retained. A new feasible point was used to prove each intersection nonempty, never to fix all its bits. Thus for this fixed σ and restriction the uniform completion probability of edited noncoverage is at least 2^(−O(KT(H+√N))). This is a direct count on the final affine set. No independence of successive optimization choices is asserted.

Averaging gives the same bound times 1−o(1). To pass to the original independent logical distribution, each edited logical point has at most 2^O(H²K b) preimages, as all changed locations are fixed once the permutations are known. Physical copies of a logical bit introduce no entropy loss. Consequently the original uncovered mass is at least

    (1−o(1)) 2^(−O(KT(H+√N)+H²K b)) = 2^(−o(m)).

Indeed H² K b≤q^(0.13+o(1)), and KT√N≤m w^(2−C/2) up to a constant. Neither this counting argument nor the good-restriction probability implies that most original codes are uncovered. The constant unit-clause list in D20 still covers most of this family.

**Review status.** Analytical audit of the joint construction. Check the block power address, affine translation at each pivot, survival of all prior equations and the logical preimage count. The result leaves larger candidate lists and unrestricted selector lengths open.
