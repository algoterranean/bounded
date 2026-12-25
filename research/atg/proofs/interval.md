# PI-8b · Exponential menu cost throughout long intervals

**Claim in O.** With one recursive oracle A, NP^A ≠ coNP^A and a uniform FP^A refuter as in [PI-8](oracle-barrier.md), there are arbitrarily large admissible M_j such that for **every** admissible m between M_j and M_j^j, for j sufficiently large,

    2^(δm) ≤ C(m,m^j) ≤ τ(m,m^j) ≤ 2^m

for one absolute δ>0. Here τ is the minimum number of fixed satisfiable formulas hitting every m-bit O-table, meaning that some formula in the menu is a failure of that table. C permits nonnegative weights with each table hit to total weight at least one. Adding one chosen satisfying assignment to each formula changes neither value. The lower bound also holds with the larger common horizon M_j^(j²). In particular, for any fixed exponent the same lower bound holds eventually in these intervals. A smaller horizon may give infinite cost. The conclusion would fail if every oracle with the first two properties violated the lower bound at some admissible length in each sufficiently late candidate interval for each δ. No assertion about the intervening gaps is needed.

**Construction.** Keep all diagonal stages, pins and controls of PI-8. At protected epoch j use s just after the freeze, H=2²⁰s⁴, q*=2^(4H), M_j=m(q*), U=M_j^(j²). Take the preceding N so large that H≥(100j)^16, all earlier epoch tag lengths are smaller than the first current one, and all earlier individual 11 pins have length below the first current tag length. This is possible by the PI-8 induction. Then log₂ U=O(j²H)=o(H^(5/4)). At every scale h=H,2H,4H,… less than U use tags of length b_h=⌊h^(5/4)⌋. The lengths are strictly increasing and can be calculated by integer comparisons.

For each eligible F with H<n≤U, make records at **every** scale h<n, with the same address grammar and one common correct stream when satisfiable. As soon as a program or another selected witness touches any eligible bit of any of these records, enqueue *the formula*. Resolve the formula once and fill all its scales together, respecting every pin. The key point is that the work done in bulk need not be charged against the incidental pins. Each such address is disjoint from every other formula and completed before the next batch.

For a native batch let T=2²⁰m⁴. Let W sum distinct processed formula lengths and P sum the lengths of queried tuple arguments of the chosen witnesses. Each distinct queued formula has its own distinct incoming address of length at least twice its size. Each tuple bit requires at least nine serialized bits, so

    2W ≤ T+P,    9P ≤ W,    17P ≤ T.

For a seed use T=2|F|. Repeated empty tuples can occupy only one address. No scale factor enters any bound. The only extra non-query output pin belongs to 00. Hence for each F at most D=2(2²⁰U⁴+U+1) tags **in total across its scales** are spoiled at first resolution. Later pins observe completed records. The number of expensive 11 cells written at resolution is finite. None can touch 00, 01 or 10. All earlier diagonal and freshness estimates survive. This is a single construction, independent of tables chosen below.

**Simultaneous table sizes.** Fix q with m=m(q) in the interval. Let L=⌊log₂ q⌋, κ=2^(−20), S the last scale with b_S≤κm. Uniformly for large epochs, b_H≤κm, S=Θ(m^(4/5))=o(q), 2S<U and b_S=Θ(m). For each h<S a common good tag exists for all satisfiable F of lengths h<n≤2h. Indeed

    2^(2h+1) D < 2^b_h,

since log₂ D=O(log U)=o(H^(5/4)). Fix those tags. Leave the last tag free. Use it for S<n≤U. For n≤H take a short trie correct in the **final** oracle. Its use is existential. No online construction of that trie is needed in the simulation. All of the resulting tables are among the programs already processed.

**Implementation.** Use [A's controller](../results/A/cycle5.md) with L as above, k=L−5 and chunk length ℓ=⌊L/2⌋. Each packed prefix is 11 followed by unary b_h, a zero, and the chosen tag. Since Σ b_h≤2(b_S+1), their total chunk count is at most 12κm/L+O(L). For all sufficiently large q, m≤80qL and 2^k>q/64, so there are enough slots. The complete shared address tree costs fewer than 2^k states and the dictionary with terminal flags fewer than 4·2^ℓ. Fixed stride and start address routines use O(L²) states. Count up to S+1 to classify the input and rewind with the chosen scale. This uses O(S+L) states. The short trie uses O((H+1)2^H) additional states. The total is <q. Unused rows are legal padding.

The address tree consumes a k-bit chunk index from the first work tape. The dictionary emits that chunk directly to the query buffer. A blank separator protects the stream index from counter carries. A terminal flag selects the remaining input and index routine. A mode bit on the second tape identifies the header or payload on return. The two work tapes and the specified O buffer suffice. There is no random access to the description. See A's report for head moves, overflow, countdown, cleanup and gap decoding. Classification can be repeated on each query. The short-input time is at most 2n+3. A correct long stream costs

    O((n+b_h+L)√n + n log(n+2)) = o(n²)

uniformly. Indeed h<n, b_h/n^(3/2)≤H^(−1/4) and L/n^(3/2)=O(j/√H). This checks in particular the smallest long inputs at the **largest** table size. Every stream relied upon fits the inclusive deadline.

**Fractional lower bound.** Draw the final tag uniformly. Every fixed satisfiable F through U hits with probability ≤D/2^b_S. For n≤S this probability is zero. If a fractional menu covers every table, averaging gives 1≤C D/2^b_S. Thus log₂ C≥b_S−log₂ D=Ω(m). The actual refuter supplies at most one formula per code, of length below 256m²≤m^j eventually. This gives the upper bound. All choices of tags for this argument occur after fixing A. In contrast, the refuter uses one fixed polynomial clock across all m.

**Scope.** Arbitrary fixed polynomial menu budgets and exponents, separation even of nondeterministic complements, and any lower bound on batch information implied by these fractional costs can coexist with a refuter in O. A transfer to v1 would need a substantive argument about ordinary syntax or uniform computation. See [PI-9](batch.md) and [independent review](../results/X/cycle7.md).
