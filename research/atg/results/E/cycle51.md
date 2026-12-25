# E51 · Adjacent native intervals from compressed keys

Cycle 51, E, revision 1. Requested review by PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-59–61](../../proofs/native48.md), [L22](../L/cycle22.md). The original v1 format, two work tapes and inclusive (r+2)² clock are unchanged. All verifying assignments of exact length count. The **language is restricted by occurrences**, with no clause-width restriction. No separation hypothesis.

## E51a · Audit of X49b

[X49b](../X/cycle49.md) passes, including its cap c(r)=max(2,floor(h/l)), h=binaryLength(r+2), l=binaryLength(h+2). The proposition is independence of the cofinal interval assertion of [X49a](../X/cycle49.md) with this growing cap. Its negation is eventual failure for every eligible table. I checked the following potential failures.

* For s chosen positions the product of positive pairwise differences has at most O(h³) binary digits. If every modulus through h⁵ caused a collision, every such modulus would divide the product. For m=h⁵ every binomial coefficient of order m divides lcm(1,…,m), since each prime power ≤m contributes at most one carry in the factorial valuation difference. The maximum coefficient is ≥2^m/(m+1). Thus a good modulus exists eventually. Selected residues occupy O((h/l) log h)=O(h) bits, hence a number polynomially bounded in r. Small lengths can be hardwired. For scans with reserve C larger than c(r), take h from the module horizon instead. All key ranges are polynomial in that horizon. This proves the standard interpretation of the bounded-number count test. The needed implications hold by T₀, without asserting V⁰ proves the general number-theoretic bound.
* The reserve C can be chosen uniformly over r≤N at a module horizon N by taking the maximum, Θ(log N/log log N). No monotonicity of the cap at digit changes is assumed. Include r in the protected key, not just the reserve. A pass for each short name and ordinal through C uses a fixed number of p-bit registers with p=O(log N), saturated counters, and O(p²) steps per token. Earlier count values, the currently matched record and partial updates are shallow by the preceding tests. Long runs use first anchors as in [E49c](cycle49.md).
* Preprocessing, key trips and emission cost respectively O((r+1)√N C log² N), O(N C² log² N) and O((r+1)√N C log N). Dividing by r² at the stated floor gives O(C/log N), O(C²/log⁴ N) and O(C/log² N), all vanishing. ROM costs remain below the raw and live budgets of X49a. Opposite polarity follows from [E49b](cycle49.md) because the new cap is always at least two.

## E51b · Covering adjacent modules

**Proposed theorem.** Fix positive rational ε and rational 0<δ<1. Use either a fixed standard occurrence cap c≥2 or E51a's growing cap. In T₀ and V⁰ the following assertion and its negation are unprovable.

    ∀a ∃n>a with 3|n ∃valid E of raw length ≤n^(3/4+ε)
      ∀raw F with n^δ≤r=|F|≤n
        ∃full v1 trace through (r+2)², halted by the deadline,
          accepting only with a verifying output,
          accepting if any internal assignment verifies.

Use the [PI-59](../../proofs/native48.md) quantifiers and marked traces, clearing denominators. Its negation says that at every sufficiently large admissible endpoint every such table fails somewhere in the interval. In the [E49b](cycle49.md) model the endpoint alone already forces such failure. The new direction is consistency of the displayed assertion. The cost of reaching arbitrarily small **fixed** δ is a larger raw allowance than PI-60. No unbounded collection of δ's on a common table is asserted.

### Architecture and cost

Choose rational β>1/2 and a>0 so close to 1/2 and 0 respectively that β+4a<1 and (1+β+4a)/2<3/4+ε. Take the least fixed b≥1 with β^b≤δ. At n use b modules with horizons N_j=ceil(n^(β^j)), 0≤j<b. Use module j for N_(j+1)<r≤N_j, with the last module covering ceil(n^δ) through N_(b−1) inclusive. The last floor is at least of order N_(b−1)^β. Thus every chosen module has r≥Ω(N^β) for its own N. There are no gaps. Across cofinal designations n_i=3Q^(K^i), choose a fixed integer K with K β^b>1. Every smaller module, including those of earlier tables, then has horizon ≤O(N^β).

Dispatch by counting the raw bits on A using a fixed O(log n)-digit register and fixed-duration carry sweeps, saturating on overflow. Compare with the finitely many hardwired boundaries, rewind input and erase the register to blanks before entry. This costs O((r+1) polylog n) time, polylog n states, no n-state length dispatch. All intermediate fields are shallow from r and the elapsed digit phase. Use global state offsets as in [X48b](../X/cycle48.md), translating halt labels and static fields. There is no preloaded advice tape.

At module horizon N use E49c's occurrence preprocessing with E51a's modification if appropriate. Take L a power of two of order √N C log N for key and answer, including r and defaults. Use [X48c](../X/cycle48.md) at scale **L** with L^a chunks, d>4/a fixed boards, groups of G=Θ(L^(β+3a)) bits and LG bits per header pool. Round chunks to a power of two. The [E48](cycle48.md) address tree and parity chains need no changes except chain lengths. Keep the entire key on tape B beyond the header as in E49. The other live register strip has O(log N) cells.

| Resource per module | Cost with fragment-dependent constants |
|---|---|
| Raw bits, including widths and all 36 rows | O(L^(1+β+4a) polylog n) |
| Header and scheduled parity visits | O(L^(1+β+3a) polylog n) |
| Repeated key trips and overwrites | O(L²+L log n) |
| Preliminary scans, rank sweeps and emission | O((r+1)√N C log² n) |

The raw sum over b modules fits n^(3/4+ε) by strict slack. Live parity visits are o(N), key trips O(N polylog n), and the other times are o(r²) since β>1/2. Thus every requested execution fits the inclusive clock. The constants depend on a fixed fragment. All clocks and state charges are physical. A small module need not execute the other modules.

### The interface that makes adjacency possible

Use [PI-54](../../proofs/total44.md) on a separate compressed solver for each module. Its arguments are **only** L-bit keys with guards. Return the decision, the selected path information, and decoded record or backup fields needed to reconstruct the ROM operations. For example return the header and every visited logical group's prefix parities on the selected path. Their number is polynomial and, for a fixed physical description and key, the whole reply is deterministic. Complete unused calls by ordinary ROM operation on that key. Do not return an arbitrary raw-input preprocessing trajectory as part of this oracle.

The raw requester performs the following by shallow maps. Determine dispatch and preliminary validity. On a pass compute the key with the prescribed padding. From the key, local ROM reply, program and raw word reconstruct the whole global L22 rectangle, including earlier register contents, overwritten cells, clock shifts, output through the actual maximum, and the frozen halt. These are the [E49](cycle49.md) operations, with the fixed dispatch and offsets added. On preliminary failure return the direct rejecting run. At speculative stages with processed originals the visited group prefixes are shallow by one edit per pool and truncated paths default as in PI-54. A mismatch of words with the same key can change the global trace, which must be recomputed. It cannot change validity of the compressed witness. Terminal violating witnesses are projected to key records, with expansion back on the actual word. All true universal bounded implications transfer through T₀. No assembly of a vector of independent solver replies for a growing list is required.

At the estimate for a slot of scale L, fix all other originals. A smaller scale M is O(L^β polylog L). There are O_fragment(M) edited positions **in the logical bank** of that module, hence exp(O_fragment(M log M)) possible physical versions including all control copies. For each normalized M-bit key and version, local replies are unique. Thus all smaller fields and replies admit at most exp(O_fragment(L^β polylog L)) frozen tuples by [L44c](../L/cycle44.md), independently of the raw-word length of a smaller request. The global description is assembled with fixed offsets from these versions. This count is used for probability only. No smaller originals enter the larger implementing maps as advice. Protect normalized key inputs to the smaller oracles along with guards, incoming tests and local records, totalling O_fragment(L) bits. The long raw words and traces enter intermediate maps only.

### Check of the two restrictions

For each frozen tuple use star rate L^(−a/2) and depth cutoff t=ceil(L^(β+a/2)). The [criticality estimate](../../proofs/criticality.md) dominates the frozen tuple count, including its polylog factor. All pools retain order their expected stars. Independently retain each such star at rate q=L^(−β−a), fixing other stars back to their originals. In a restricted nonrepeating tree of depth t, paths through k surviving free coordinates are specified up to that point by their levels and the k answers. Other queried bits follow the fixed original. Failure of the depth-k bound therefore costs at most (2tq)^k. Take k>6/a and union over the O_fragment(L) monitored bits for this tuple. Chernoff bounds leave Ω(L^(3a/2)) final stars in each group and L times as many per header pool. Test relevance by probing the two paths of a sensitive pair using at most 2k+1 toggles. The total number of relevant stars is O_fragment(L). Some chunk has at most L^(1−a/2) spoiled groups. Shifts on d boards cover all positions because L·L^(−ad/2)<1. Flip only unmarked stars, at most one per pool.

Use L² simultaneous thinning trials, testing the actual augmented monitor with replies frozen, with no-edit fallback. Each tuple and target fails with probability at most 2^(−L²) for sufficiently large L conditional on the first good restriction. This covers the entire tuple and target count. The construction needs no access to the trees. The procedure remains shallow with a fixed number of actual smaller calls, because every fixed-size probe, shift tuple and trial is enumerated externally. Apply the joint fixed-tape argument of L44c without conditioning on successful larger slots. Replaying in decreasing module sizes leaves a finite list of smaller calls. The PI-54 rejection rollback, compactness and ground hull now give the desired model. The scale inequalities are fixed before the fragment.

### Reproduction and next falsifier

Run python3 -B verify.py --lean from atg for the inherited controls. For an exact exponent check take ε=1/20, β=11/20, a=1/200, δ=1/10. Then b=4 and the state exponent before logs is 157/200<4/5. Independent review should seek a globally required reply bit depending on a raw word that cannot be synthesized outside the local oracle. Such a bit would invalidate the sparse count. The construction also fails if its raw length dispatch is replaced by an unrolled n-state chain.

Without the occurrence cap L can be linear. The corresponding live term then has exponent 1+β+3a>2β, so this timing proof fails. This is no general lower bound. H40-SQUARE, unrestricted adjacency and NoRef₂ remain open.
