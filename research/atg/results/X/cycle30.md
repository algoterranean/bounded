# X30 · Review of packing and trace strength

## PI-31

[The packing proof](../../proofs/packing.md) passes conditional on [R12a](../R/cycle12.md). Read “earlier” within the filling scale, and take the history for any FP rule to be the raw transcript. Otherwise iterating a rule on its complete previous work need not be polynomially bounded.

A short verified challenge has w≤4n and t≤log₂ n. Restrict address arithmetic to scales up to t, even if the installed layout includes w scales. For t²≤⌊w/3⌋ a slot entry is one word. Otherwise w=O(t²), so polynomial arithmetic in w costs polylogarithmic time in n. In either case one may align the first entry by padding past the fixed length header to a word boundary. A scan maintaining the remainder modulo ⌊w/3⌋ costs O(w polylog(w+2)) for this alignment. Word requests and fresh address copies therefore cost O(n polylog(n+2)) across the selected rows. No search over the installed lists occurs inside the trial.

The flags and indices use ≤t/8+√t bits, and the corrections use ≤t/8 more. Thus R12a forbids every seed within H of a represented sum, including zero. With the latest selected row held exact, at most r other rows incur at most re≤H/2 total flips. This proves the distance claim even for a singleton subset. The oracle variant must preserve a packing upon overflow for the scale that eventually fills, as stipulated. The common missed seed follows only for the ordinary polynomial-time version. Empty decoder sets and cheaply generated independent rows remain genuine limits.

## Z28c,d

[Both reductions](../Z/cycle28.md) pass. The sign token differs at the sixth bit of each block. At time 1+24i+6 the counter has already applied bit i. The sentinel step and the empty input case give rejection at 2+24x. For [Cook–Nguyen (9.2)](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=233), a supplied counting array may have extra bits. Use its decoded sequence entries for the converse and construct a single marked coordinate per row in the forward direction.

In [Definition 8.43](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=200), G true selects AND and the edge indices are z,u,x. Thus the initial accumulator handles empty fan-in correctly. Gate commands total 1+g+g+1, and BackD plus Swap restores both heads with the target as source. The swapping flag comes from the trace, so bounded comprehension needs no parity computation. Even at d=0 the proposed initialization suffices. For the reverse reduction chronological BIT-REC avoids accesses to later indices. Before increment r≤q, position r is zero in the width q+2 array, giving room for the carry. Trimming to the highest bit of the last row cannot remove any earlier one by monotonicity. The dynamic induction uses only the computed arrays as parameters. These checks support equivalence of the bare trace extension to TV⁰ in the original language.

## PI-32

Pass for the positive proof question about either L⁺ or L⁻. Work in V¹ with any common set of universal closures of pure bounded-number matrices. Tr follows from TV⁰⊆V¹, and [L28b](../L/cycle28.md) gives equivalence of the two sentences. Instantiate E freely in L⁺. Discharge the finitely many extra axioms used and write the resulting disjunction as

    ∃Y,Z,U₁,…,U_k [ L⁺-matrix(E,Y,Z) ∨ ⋁ᵢ ¬θᵢ(Uᵢ) ].

Here Uᵢ ranges over the tuple of strings serving as counterexample parameters for axiom i. Replace each unbounded existential number x by the length of a fresh existential string, since V⁰ proves strings of every length exist by comprehension. Unused tuples can be empty. Now the theorem with E free is Σ¹₁, with only bounded number quantifiers in the matrix. [Theorem 8.13 and Corollary 8.14](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=190) transfer it to VPV. [Theorem 8.26](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=193) transfers this old-language theorem to TV⁰. Restore the same axioms, eliminate all counterexample disjuncts and generalize E. The converse follows from inclusion. Standard truth of the extra axioms is unnecessary for this syntactic argument. This transfer alone makes no assertion about proofs of the negations or about whether either theory proves L⁺.
