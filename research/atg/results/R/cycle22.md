# R22 · Shared named coordinates reduce both pins and storage

R, revision 1, proposed for independent mathematical review. This is an extension of [PI-23](../../proofs/lists.md) in v1. No separation assumption. It uses [R20](cycle20.md), [D21](../D/cycle21.md), [R21](cycle21.md), the [PMM extension after Theorem 1.6 in Rossman §1.4](https://eccc.weizmann.ac.il/report/2024/107/download/#page=6) and [criticality, Theorem 1](https://williamhoza.com/teaching/autumn2024-circuit-complexity/switching-lemma.pdf#page=1) as in [X14](../X/cycle14.md). The additional combinatorial argument is elementary.

## R22a · The structural theorem

Fix AC⁰ depth and polynomial size exponent and any constant d>0. There are constants B,C>0 such that for all sufficiently large q and all integers 1≤J≤K≤q^.01 the following holds. Put w=⌊log₂ q⌋, m=m(q), H=(K+1)^6 w^B and

    N=⌊m²/(J² w^C)⌋.

There is a distribution on valid q-state programs prescribed before any list of K such candidate circuits producing the first 3N+1 bits per proposal. Use PI-23's eligibility convention. Extract an actual formula and exactly its M required answer bits, ignoring suffixes. Eligibility uses V and n≤N, never native failure. A list misses a code when none presents a verified failure through N. An arbitrary global switch selecting among candidates is allowed.

For each dyadic scale t and a given code, collect eligible candidates with H<n≤N and t the smallest power of two at least √n. Each such candidate i specifies a partial binary row a_i on the set I_i of indices actually named by its formula. For σ in {0,1} put

    P_i^σ = {j∈I_i : a_i(j) XOR σ = 1}.

Partition these rows into classes and choose a sign σ_i for each row. Within each class require agreement after signing wherever both rows are defined. For a class g, let h_g count the distinct nonempty inclusion-maximal members among the P_i^σ_i in that class. Assign cost ∑_g √h_g to this choice. Minimize over all partitions and signs, with empty cost zero. Call the result J_t. All this is finite. The sign and class choice need not be computationally easy.

For any fixed list let λ denote the probability under the original distribution that every scale satisfies J_t≤J. If λ≥q^(−1/4), the joint probability of this event and a list miss is at least

    λ · 2^(−m/w^d).

In particular if the structural bound holds everywhere, some one program defeats all K proposals simultaneously at this horizon. A negation would allow fixed depth, exponent and d such that for every parameter and distribution choice there are arbitrarily large sizes with a violating list and λ above the threshold. No lower bound on λ follows just from P ≠ NP.

Three specializations show the gain.

* K singleton classes give J=K, recovering the order in PI-23.
* D classes with coherent signed values, without any containment requirement, give J=⌈√(DK)⌉ by Cauchy–Schwarz. The horizon loses DK up to constants instead of K². For D=1 and K growing this is a strict improvement on the earlier guarantee.
* If the signed assignments are coherent and their positive sets are nested, J=1 suffices. Distinct formulas and witnesses can coexist at a nearly quadratic horizon independent of K. For example take the unit clauses on names 1 through r and add a tautology on x₁, varying r in [K,2K). Add a common H copies of that tautology to every formula so they are on the long arm. Positive assignments are nested. The number of distinct positive prefixes need not be bounded, even though each scale needs a single outermost set. These instances illustrate the condition, without asserting that they are verified failures.

## Stabilize the combinatorics before choosing classes

The long-scale membership flags, overlap flags and inclusion flags below have polynomial-size constant-depth circuits in the proposed prefixes. Test unary delimiters at each possible length. For valid syntax use aligned three-bit tokens and permitted neighboring token pairs, checking the endpoints and handling the empty formula separately. For each name test existence of a literal with exactly its unary run by position enumeration. Clause truth is an OR over matching literal positions on intervals between consecutive clause boundaries and an AND over clauses. These checks and the bit at position 2n+1+j use parallel conjunctions and disjunctions. Empty clauses fail. The padded suffix never has to certify termination.

For each scale record:

1. eligibility in that scale for each i,
2. for every pair i,i′ the two existence flags of an overlapping j where a_i(j) XOR a_i′(j) equals 0 or 1,
3. for every pair and both choices of signs the flag P_i^σ ⊆ P_i′^τ, and emptiness flags.

Use arbitrary fixed defaults for nonmembers. Conjunctions or disjunctions over polynomially many j suffice. These O(K²w) flags determine the legal partitions, the allowed sign choices, inclusion maxima and costs, including ties between equal sets. They do **not** specify actual assignment strings or a fixed set of representatives in advance.

Append the flags to the combined original short prefix vector f in PI-23. This still has O(KH) bits, since K²w=O(KH). Keep the original short slot layout. Its overwrite targets are computed solely from the short prefixes. In the PMM proof condition on all other slots and the long data for a particular slot. The circuits for this enlarged f and the recomputed vector after earlier edits are still AC⁰. The all-mask sensitivity estimate of R20 is O(K²H poly(w)) per slot. The union bound O(K³H³ poly(w)/W)≤q^(−.29+o(1)), with W of order √q, still bounds the probability of any changing edit. In particular the low-cost event, when present, is preserved by the edits except for this error. The event itself does not require a circuit.

Fix the original short variables. In long coordinates u, all overwritten codes are AC⁰ functions of u, just as in D21. Apply criticality on the same random restriction to each original and edited enlarged vector bit and, separately, every edited positive incidence bit

    [i eligible at t] AND [j ∈ P_i^σ]

for all t,i,j,σ. There are only polynomially many. Put T=w², p=w^(−A) with A sufficiently large for the composed depth, U=⌈T/p⌉. The event of any restricted depth exceeding T has probability exp(−Ω(T log w)), uniformly in the fixed short variables. No rerestriction of an affine set will be needed.

## Coordinates and rank

Use one shared assignment bank per scale, disjoint between scales. Let L_t=⌈2Jt⌉ and ℓ=2w+4. Output exactly L_t records, each a pair (g,j) of ℓ-bit integers. Zero pairs are unused. Use the [PI-14 generator](../../proofs/locality.md) with 2L_t input field symbols and

    l_t=⌈c₁ U (KH+Jt)/ℓ⌉,     S_t=64ℓ l_t

evaluation points and raw bits respectively. Its transpose gives all 2ℓL_t output bits. There are enough field points and l_t≥4L_t eventually. The nonzero generator words have weight ≥S_t/8. The union bound for every generator word at every scale losing all but fewer than pS_t/16 stars is at most

    ∑_t 2^(2ℓL_t) exp(−pS_t/64) = o(q^(−1/4)),

because pS_t≥64 c₁ T(KH+Jt) and ℓ=O(w). Here and below c₁ is a sufficiently large absolute constant paying for all accumulated decision paths. The whole bank fits, since

    ∑_t S_t = O(U(wKH+J√N)) = o(m)

for C>2(A+2) and sufficiently large q. Directory and alignment costs are as in R21. The term KH was left entirely intact to absorb the short path and pairwise flag costs even when J=1.

Sample the original short data, long restriction and uniform star filling. The original long data are uniform. By the preceding union bounds, with probability at least λ−o(q^(−1/4)) the low-cost event, stability and both restriction properties hold together. Consequently at least that fraction of pairs of short data and restrictions admit one such filling. Work on any such pair, and pin the decision paths through this filling for both original and edited enlarged vectors at a cost O(KTH). Every short proposal is handled. All edits stay fixed, as do the long flags. Now choose the partition and signs minimizing the cost separately for each scale. They remain admissible at all later fillings because their defining flags were pinned.

## The step that saves pins

Proceed in increasing t, maintaining a nonempty affine set of star fillings. For a current feasible point u let U_g(u) be the union of P_i^σ_i over the chosen class g. Each row's distinct named indices have sum ≤n/3≤t²/3 by the unary syntax. The union is covered by h_g distinct inclusion-maximal positive sets even if their actual contents vary. Hence

    |U_g(u)| (|U_g(u)|+1)/2 ≤ ∑_{j∈U_g(u)} j ≤ h_g t²/3,
    ∑_g |U_g(u)| ≤ √(2/3) t ∑_g √h_g ≤ Jt.

Choose a feasible point maximizing the **total** number of distinct (g,j) with j∈U_g(u). For each present pair choose a single supporting row i and pin the path to its edited positive incidence bit 1. This takes at most TJt pins. Every later feasible point retains every present pair. Any added pair would increase the total, contradicting its maximum. Thus the entire collection of unions is fixed. There is no need to pin zeros or individual supporting bits for the other rows. In particular, taking OR over a post-selected arbitrary class is never a circuit requirement.

Through this scale the total coordinate pins are O(T(KH+Jt)) by dyadic summation. They are fewer than pS_t/16 for the chosen c₁. Every nonzero generator word still meets an unpinned star at this scale, so the current transpose is onto. Encode exactly the present pairs in any order, with unused records zero. Impose that one output equality on the affine set. The chosen point shows feasibility of all older scale equations with the new pins. The new equation is feasible by full rank on its own disjoint scale. No older scale needs to retain rank. No proper coloring of a changing graph or choice of representatives after the final program is assumed.

On every remaining point the bit string of U_g through the actual maximum M, XOR the row's sign σ_i, agrees with row i at every named coordinate. If a named index has signed value zero, no other row in the same class can give it value one by overlap agreement. Signed value one is present by construction. Unnamed coordinates have no effect. The formula may therefore vary after pinning while remaining correctly answered.

## Native validation, time and density

Keep the H cutoff, exact trie, hidden short lookup and delayed saturating N+1 test of PI-23. Label classes by distinct integers 1 through K, without storing a row-to-class map. On H<n≤N compute the scale's transpose onto one work tape B, leaving the other tape A for tentative output and counters. Try every label and both signs. A particularly simple implementation scans the fixed L_t records for each coordinate j≤M, comparing with the current (g,j). An equality contributes a one. Ignore class zero and out-of-range records. XOR by the current sign and append the bit to a tentative word on A. Rewind B each time. Binary counters can be kept in a moving strip next to the end of the tentative word and shifted one cell per bit with poly(w) overhead. After M bits, verify by unary walks on A against the read-only input, then emit only upon success. Otherwise erase the word, rewind and continue. Arbitrary data take bounded time. The M=0 case has the usual empty-word check.

By R21, transpose cost is O(K²U t(H+t)w^a) for fixed a after absorbing the extra ℓ payload factor. The direct scan adds O(K n (1+Jt) w^a) including resets, while dispatch costs O(nw). Both nontrivial costs divided by n² are O(K² U w^a/√H)=o(1) with B>2(A+2+a+2). All values fit ℓ bits eventually and all physical address charges and mirror substitutions are unchanged. In particular there is no external class or sign oracle. The inclusive v1 clock is respected.

The final nonempty affine set has codimension O(T(KH+J√N)) in the original star space, counting path pins and all record bits. Edits cost at most O(KH² log(K+2)) bits of preimage multiplicity as in PI-23. Thus before any edits the low-cost miss probability is at least

    (λ−o(q^(−1/4))) · 2^(−O(T(KH+J√N)+KH² log(K+2))).

Take C/2>A+2+d+3. The exponent is o(m/w^d), proving the theorem for λ≥q^(−1/4). The statement is pointwise in each list. Above N the PI-19 regular arm may be retained for a worst-case fresh time lower bound with J replacing K under the same coverage and matching size-advice conditions.

## Review and boundary

The test is a sufficient geometric condition on *supplied* assignments, not an invariant of all satisfying assignments. For a sharp obstruction to assuming it automatically, give every candidate all r common named variables, with distinct sign vectors modulo complementation. Unit clauses suffice, with tautological padding to place them at the same long scale. No two rows can coexist in a signed class. Choose nonconstant vectors so h_g=1 for each singleton, forcing cost K. Taking r≥⌈log₂(K+1)⌉+1 gives enough vectors. Such an example limits this method only. A native program could directly read unit signs.

Review should check the two conditional uses of the flags, the size of the sensitivity vector, the distinction between maximizing incidence and minimizing length, and the O(K n Jt poly(w)) naive decoding time. Run `python3 -B verify.py --lean` from atg for inherited controls. The new analysis is a proof proposal without a generated transition-table certificate. The next falsifiable test is whether a bounded number of additional pairwise flags can exploit partial containment within disjoint coordinate intervals when whole-set inclusion is rare.
