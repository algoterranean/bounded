# PI-24 · A rank obstruction on actual selected replies

PI, with independent audit and a simplification by [X22](../results/X/cycle22.md). Model v1, no separation premise. This is an extension of [PI-23](lists.md) with a different measure of sharing from [R22](../results/R/cycle22.md). A selected reply means a response of the proposed selector on the actual edited code, not a pair declared in advance. No efficient procedure for finding those codes is assumed.

## Theorem

Fix a depth and a polynomial size exponent for AC⁰. For all large q and all integers 1≤r≤K≤q^0.01 put w=⌊log₂ q⌋, m=m(q). There are fixed positive integers B,C and a family of valid programs chosen before the circuits. Use

    H=(K+1)^12 w^B,     N=⌊m²/(r² w^C)⌋.

Suppose a selector on this family always presents a valid failure through N using the prefix of one of K candidate AC⁰ strings through 3N+1. The choice among them is arbitrary. On the scale t, the least power of two ≥√n, normalize each eligible pair by retaining its assignment only on named indices, zero elsewhere through N. View it as a binary row. Use eligibility V as in PI-23.

Then some scale with H<n≤N admits r+1 **linearly independent normalized rows over the binary field**, each selected as an actual failure on a possibly different member of this family. All r+1 also coexist as eligible candidate rows at one final code, with distinct candidate indices. They need not still be failed challenges there. If the assumed selector misses, no such rank conclusion is required. A falsifier would give covering selectors at unbounded sizes with no such set of actual replies for any construction or constants.

Consequently a list of eligible rank at most r at every scale on every input cannot cover the family. A bound of r on the span of all actually selected responses pooled by scale over the family also suffices. A bound on the rank of one chosen response per individual program is vacuous. If r=K the number of rows alone is impossible. This recovers PI-23's order of horizon. For r≪K we improve its denominator from K² to r² under a structural hypothesis.

## Protecting a row

Use the short trie, whole-pointer slots and simultaneous edits of PI-23, with the larger H. The short state bound O(H³KW(K+k+1)) with W of order √q and k=⌊log* W⌋ is q^(0.88+o(1)) or less. The short edit exception is O(K³H³ poly(w)/W)≤q^(−0.11+o(1)). Thus a stable short completion still exists.

For each edited candidate use the following extra circuits. Determine eligibility by the unary syntax and interval tests, with the binary length by disjoining over all delimiter positions. For every name j use the disjunction of all literal occurrences with exactly that unary length AND the corresponding selected assignment bit and eligibility. These are the normalized row entries. Also include their ORs over all intervals. With fixed exponents this is a polynomial number of polynomial-size constant-depth circuits. Jointly restrict as in PI-23 after substituting all edits. Pin at a stable point the original and edited short prefixes and each edited candidate's eligibility and length, at a total cost O(TKH), with T=w². The selected index need not be stable.

There are at most t distinct named variables at scale t since 3u(u+1)/2≤n for u distinct names. A normalized word therefore has at most t ones. Keep all its ones and one zero OR over each intervening gap, including the initial and final gaps. Fix their decision paths at the chosen feasible point. This fixes the entire word in O(Tt) coordinate pins. Zero entries at unused indices matter. This method relies on simultaneous AC⁰ interval tests and does not replace the guard argument for general local bit trees.

## How to install only independent replies

At each scale reserve r records as distinct blocks of one [joint transpose](../results/D/cycle21.md). A record at stage j, starting from one, stores one sparse word as t fixed-width indices with zero sentinels, and K coefficient vectors of j bits. Use ℓ=2w+4 bits per index. Since t≥√H≫K², even padding the coefficient subarray to Kr bits per record gives O(tw) bits per record. Let p=w^−A be the star probability and U=⌈T/p⌉. Use the same concatenated code with binary dimension rounded up from the total record size to a multiple of ℓ and

    S_t=64ℓ⌈c₁U(KH+rt)/ℓ⌉

variable bits per scale. Nonzero generator words have weight at least S_t/8. Union over exp(O(rtw)) words and O(w) scales gives ≥pS_t/16 surviving stars on each support except with probability o(1), as pS_t≥64c₁T(KH+rt). The sum O(U(wKH+r√N)) is o(m) for large enough C. The short edits, circuit simplifications and support conditions have a common good restriction and stable filling by addition of the failure probabilities.

On a long formula the native controller first tries all zeros. Then for each stage j=1,…,r and candidate i=1,…,K it tries the prescribed binary sum of words 1 through j, using the coefficients in record j for i. Only the first M bits are needed and are buffered and verified before emission. Later malformed or arbitrary records cannot interfere with earlier trials. Use the [R21](../results/R/cycle21.md) fixed boundaries and resets. The existential choice of the coefficients is made when imposing the equations below. The program performs no matrix inversion.

Choose a feasible code of **minimum actual selected failure length** on the current affine set. The short edits guarantee n>H. At its scale let j be the number of installed words, with j chosen pivot positions giving an invertible j by j minor. For every candidate, earlier path pins preserve its values on these pivots. Record j specifies the unique combination of stored rows matching it on those positions. For j=0 this is the empty sum. If the current selected word belonged to the span then the indicated native trial would satisfy the input, a contradiction.

If j=r this is the claimed independent set. Otherwise subtract the combination matching the current word at the previous pivots. The residual has a one outside these positions. Choose any such coordinate as the new pivot. Adding the word and this column keeps the minor invertible by elimination. Pin the whole new row by the gap test above and every candidate's entry in this new column. Compute all coefficients against the enlarged minor. Constrain just the next record of this scale to the resulting bits, retaining previous equations.

At every step the chosen point witnesses consistency of old equations with the added pins. Successive minima cannot decrease because the *same* selection function is used on nested feasible sets. Summing the geometric sequence of scales through t and using at most r records per scale bounds all accumulated pins by O(T(KH+rt)). For large fixed c₁ the joint transpose on the ambient stars after coordinate pins is still onto at this scale. Reimpose all old blocks there and the new one, leaving other scales at the chosen point for this existence argument. The affine set remains nonempty. Each installed candidate can never again be selected as a failure, because its eligibility and length persist, its normalized word is fixed and the corresponding prefix trial persists. Hence after at most K installations a covering selector forces the claimed overflow. The reasoning uses minimum actual failures solely to obtain independently witnessed rows. It does not assume that a failure survives a change of input.

## Costs and scope

Transposition costs O(K² U t(H+t) poly(w)) steps. For each candidate bit of a trial assignment, scan the relevant stored indices in order with the coefficient string accessible on the opposite tape. Even rescanning the entire O(rtw) bank for every bit and fetching coefficients by a separate scan for every word costs O(K r³ n t poly(w)) overall. Comparisons, moving counters, rewinds and verification by unary walks are included. Since K r³≤K⁴ and √H≥(K+1)^6 w^(B/2), the ratio to n² tends uniformly to zero with B sufficiently large. The basis, short table, address and controller allocations use the two-tape implementation of R21. Choose A for composed circuit bounds, B for runtime and C for storage. Inputs beyond N may dispatch to the regular controller of PI-19.

[X22a](../results/X/cycle22.md) gives a joint probability bound when the rank flag itself has a polynomial-size AC⁰ implementation, for example for fixed r. This is separate from the rank obstruction at general r. To separate R22 and PI-24, take common support and many distinct combinations of a few basis rows with a common zero coordinate. They are pairwise incompatible even up to complementation, yet have small rank. Conversely, disjoint nonempty supports with distinct single one positions are compatible but give full rank. Unit formulas realize these matrices with tautological padding. These examples certify parameter differences, not native hardness.

The result concerns supplied assignments and their normalized rows, not an invariant of the whole satisfying set. No rank promise for general FP selectors has been proved. See [the finite controls](../experiments/rank.py).
