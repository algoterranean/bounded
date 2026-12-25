# PI-92 and PI-93 · Selecting repeated bits and ordinary failure certificates

Cycles 67–71. These are separate statements in different languages. The first uses nonuniform shallow operations, the second the uniform FP language. No computational separation is needed for either comparison.

## PI-92 · Ordered extraction and one-length amplification

Use the Point hypothesis and approximate collection semantics of [L57](../results/L/cycle57.md), with distinct submitted addresses, s omissions and no increasing tuple of r erroneous submission ordinals. Work in either true universal shallow expansion of that result. At an admissible n set h=ceil(log₂ n), fix a positive standard integer C and use

    B = s + 2r + ceil(2r/h^C),       R = floor(n/B) ≥ 1.

Every fixed standard p gives Eval through min(H,h R^p) at this one length, with H satisfying the interpreter bound of [E50a](../results/E/cycle50.md). In particular H=floor(c√n) is available for a sufficiently small constant c. See [X70a,b](../results/X/cycle70.md) for the constants and guarded implications.

**Extraction.** On the h-level tree of submission ordinals flag those pointing into a designated B-copy block and carrying the specified bit. For both colors estimate each nonempty dyadic interval count to relative error δ=h^(−C−1)/64. Use exact emptiness. The thinning, normalized AND/OR amplification and final fixed wires in [E67a](../results/E/cycle67.md) and X70a give simultaneous nonuniform AC⁰ estimates. Split a unit interval recursively in the resulting child proportions. If k leaves are marked, exact ratios telescope and estimated ratios change each nonzero leaf length by at most a factor ((1+δ)/(1−δ))^h in either direction. This gives E67's injection with holes from at most K marked positions into 2K slots by left endpoints. It also bounds each marked leaf length strictly below (1+h^(−C))/k. For k≥r(1+h^(−C)), the r grid points j/r for 0≤j<r therefore occupy distinct marked half-open leaves in increasing order. The comparison uses products and sums of polylogarithmically many short integers, under [Hesse, Allender and Barrington, Theorem 5.1](https://people.cs.rutgers.edu/~allender/papers/division.pdf#page=12).

At least one color qualifies by counting in the standard proof of a universal guarantee. Verify the extracted positions directly. Their common bit must equal the original truth, since a single counterexample evaluation could be copied into all r slots. Only ordinal order is used. For arbitrary binary inputs of length 2r+g a universal extractor would compute majority of the largest odd t with (g+2)t≤2r+g by repeating each bit g+2 times and balancing the rest. Each minority then has at most r−1 entries. The shallow majority bound in X70a forces g+2≥r/log^D r eventually for some D. This rules out exact threshold as a general purpose shallow extraction method. It does not rule out other proofs about special submissions.

**Amplification.** Test all 2^h gate assignments of a short circuit in parallel. Given Eval through d, use the interpreter on at most dR gates to ask about the existence of each prefix evaluation ending after d, 2d, … gates, truncating the last segment. Use B copies of each question and dummies elsewhere. Extraction supplies a represented truth string. From a true bit take the prefix witness and substitute earlier operands as constants in the next segment. Eval through d gives the extension. Induct on the represented bits from the empty prefix. The final bit gives the full evaluation. Cap d at H and repeat externally p times. This resolves the increasing-order linear overhead issue in the true expansions. Bare V⁰ still uses the earlier r² construction with no omissions and starts at d=1.

## PI-93 · The unserved-column test

Work over U, the true universal uniform FP base. Follow [A69b](../results/A/cycle69.md), [D71a,b](../results/D/cycle71.md) and [PI-81](ascent57.md). At length m let a column v be a valid m-bit table. F_v asks for a witnessed failure of v through pair budget B=(m+2)^k. It has common polynomial length N_k(m), forward completion on any such failure and inverse projection on any satisfying assignment. A row u, also a valid m-bit table, serves v by verified success on F_v under the exact inclusive clock. Write Z(v) for an unserved column.

**Universal legality.** There is always a certificate of one of the following types.

* At most m+1 rows collectively serve all columns.
* At most m+1 columns are jointly missed in the sense that every row misses at least one. For each column a listed helper row serves it.
* A single Z(v).

Greedily cover half the remaining columns while possible. After m+1 halvings none remains. If stuck earlier, m+1 independent samples of remaining columns have positive probability of hitting every row's misses by a union bound. Attach helpers or take an unserved column. Empty lengths use the empty cover. Legality uses O((m+1)²) bits and an FP check against one universally supplied row or column. The algorithm of A69 uses the same alternatives with O(m+1) caps and explicit expected randomized NP preparation costs. The exact greedy caps need no efficiency claim.

Add any unary function H with **only** these universal legality requirements. Add the single assertion that at tag three the selected F_v is positive, using a fixed tautology at other tags. With those clauses L₂ follows. In case one project the answer on F_e, in case two use the helper's answer on a word e misses, in case three use positivity. This assertion involves H. It is not an instance of [L68a](../results/L/cycle68.md) with H erased. If PB holds at this k the assertion is standardly true for every legal H. One extra pair of B bits suffices for case three by forward compilation.

**Eliminate choice.** For fixed k use the pure condition

    T_k(m) = (∃v Z(v)) ⇒ (∃w,a Z(w) ∧ V(F_w,a)).

This allows changing the unserved column. Suppose a model has a perfect e and cofinally many eligible lengths satisfying T_k. At such a length above |e| pad e by remapping the halts and adding unreachable states. The padded table e′ remains internally perfect by a universal simulation check. F_e′ is negative by projection. Hence Z(e′), but e′ serves every positive column. Contradiction. This implication needs no choice function and no internal selection of a smallest unserved column.

PB is equivalent in the standard structure to the existence of fixed k,d≥1 such that every interval [s,(s+2)^d], s≥2, contains an eligible m with T_k(m). PB implies every T_k(m) for a working k. Conversely if PB fails choose unbounded s with one table solving all positives through max(N_k(m),B_k(m)) for every m in this interval. One sufficiently large polynomial pair horizon suffices as in [PI-90](intervals69.md). Pad to each eligible length. These tables give precisely the preceding contradiction to T_k and force tag three negative for every legal H. Thus existence of k and a standard legal H satisfying its added positivity clause is equivalent to PB as well. U augmented by just the standardly true dense premises proves L₂ exactly under PB, by this implication and the polynomial cut argument of [PI-86](unary63.md) when none are true. Mere cofinality in the standard model has only the stated internal sufficiency direction.

**Uniformity boundary.** [L68](../results/L/cycle68.md) and [X68c](../results/X/cycle68.md) use a separate axiom class J without H, with only a polynomially checkable tally witness. Their criterion requires one FP-generated positive word per length missed by all valid codes where one fixed FP attempt fails. Neither the universal test in Z nor the choice of the positive word in the third certificate has that form. Nothing here eliminates all advice, rules out PB or proves P ≠ NP ⇒ NoRef₂.
