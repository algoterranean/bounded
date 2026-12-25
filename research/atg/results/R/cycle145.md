# R145 · Avoid the provisional list with logarithmically many choices

R, Cycle 145, for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), inclusive Q(n)=(n+2)² and any satisfying answer. Paper arguments. No separation or priority claim.

## R145a · Audit of [D140b](../D/cycle140.md)

I pass the original alternative. A change to a neighboring eligibility decision, an undetected negative start or an uncharged inspection would invalidate the audit. On each kind of pair the starting token determines the kind, and the opposite order is still a pair within the same span. Ineligible windows never need a test depending on symbols outside them. The endpoints of another selected window cannot affect the parser in this one. The 8P packing eliminates at most one candidate per previously selected position. For unequal sites at distance exactly 4P, all excluded differences still have absolute offset strictly less than 4P, hence none vanishes. Sentinel clipping during an excursion is recognized on arrival, with the opposite step possible on that same scan. A register for the original position and the small offsets permits every restore. The lower bound on travel between inspections also applies when reentering the same nominal window after loss. The alternative charges possible lost successes at their actual deadline.

## R145b · Products of local permutation classes

Take unary k≥1 and positive W a multiple of three bounded by a fixed constant times bitlength(m+k+2). Divide each positive into W-bit tiles from its first data bit, allowing a final partial tile. Inside each tile allow exchanges of two consecutive complete literals of a single clause, or two consecutive complete clauses. Use the connected component under these moves as its class. Set E(F) to the **product** of the class cardinalities of all its tiles, with empty product one.

For every valid e and success-preserving uniform polynomial recompiler c (possibly e), ordinary PB yields in one polynomial horizon one of

1. k distinct positive failures of e.
2. One actual miss F of e with E(F)<k.
3. An actual success Y of e, solved by c at t≤Q(|Y|), with Q(|Y|)−t < 2Wv, where v counts the necessary on-demand tile inspections in the implementation below.

An image meeting the list, an excessive control size or an actual successful transfer violating the charge falsifies the claim. This replaces the k-site requirement of D140b by a product of choices. One tile with k arrangements, or ceil(log₂ k) tiles with two each, suffices. The guarantee no longer requires separation on the scale P. In exchange the timing charge here is measured, without the same sparse bound.

**Class invariance.** For any complete literal pair the intervening tokens have no clause delimiter, and the exchange preserves total length, the literal multiset and both endpoints. The clause operation is equally reversible. On well-formed words these exchanges can all be recognized from complete tokens in the tile alone, even when its endpoints cut through other items. Affected tokens of literals and clauses are distinguishable by their initial sign or opening token. Enumerate the graph on all raw tile strings of the given size, giving edges for these syntactic factors. A path starting from a legal context stays legal in that context. Every replacement in the class preserves every satisfying assignment and its exact length. All graphs and transition lists cost 2^O(W) by direct enumeration.

**Choice.** Use [PI-118](../../proofs/unknown95.md) through horizon b and its provisional list B of fewer than k errors. Unless outcome 2 holds, for each listed word mark nontrivial tiles in order until the product of their class sizes reaches k. At most ceil(log₂ k) per word are needed. Choose a prime p separating all different marked tile indices simultaneously, counting indices from zero. By [Z115b](../Z/cycle115.md) a prime polynomial in k+bitlength(b+2) suffices by excluding the divisors of nonzero differences.

For each marked residue and class choose independently one output member of that class. Apply each such replacement on **every** matching residue and class, leaving the others alone. For a particular listed word to lie in the image, all its marked choices must select its actual tile, by class invariance. The bad event on the choices has probability at most 1/k, since those coordinates are distinct within this word. Their sum over B is strictly below one. Fix the choices sequentially by minimizing this sum of conditional probabilities. A term is zero upon disagreement and otherwise the reciprocal product over its remaining coordinates. The conditional average equals the previous sum, so no randomization is needed. Exact arithmetic has polynomial bit length. This proves simultaneous avoidance even when many listed words compete for the same small set of positions.

**Simulation.** Track coordinate modulo Wp correcting sentinel stalls. Retain the raw trits or bits actually observed within W positions of the current input head, dropping information only outside that radius. Initially only the left sentinel is known. On every data scan include its actual bit and enumerate all possible completions of that tile, allowing a shorter final tile consistent with the scanned bits, the offset and any observed sentinel. The actual tile is included. If the pending transition of c on the substituted bit is identical for every completion, take it now. Compare the complete row, including simultaneous halt and emission. Otherwise inspect the tile by walking from this position to its beginning, then to its last bit or the right sentinel and back. Fill the cache along this walk. The total extra distance is at most 2(W−1), and even one bookkeeping step fits the stated charge. Work and output remain untouched. Continue on the restored scan. Local arrays with unknown flags, absolute residues, selected keys and control products fit polynomially including all 36 rows, destination widths and both halts.

Thus v counts only ambiguous actions encountered in the actual simulation. In particular v=0 when every actual encounter with an incompletely cached tile uses a row insensitive to the substituted bit, including reentry after eviction. No lookahead restriction on c is built into the compiler. If v=0 on all positive successes, case 3 cannot occur. Unlike [D129](../D/cycle129.md), the finite observer need not reconstruct remote actions.

Choose b polynomial in m+k+2 large enough to dominate PB of the marked bound polynomial in m+k+bitlength(b+2). The new table's positive miss pulls back to a positive Y outside B of the very same length. An e miss there supplies the batch by the retained query guard. Otherwise its c success was lost only with the displayed strict inequality. An FP selector yields generation. For a verified selector require verified prime choice and compiler, with graph reachability on the polynomial arrays, exact conditional sums and cache checks by length induction and [PI-89](../../proofs/induction65.md). The small-product escape includes arbitrarily long words consisting only of repeated identical items. No general timing guarantee or unrestricted implication follows.

**Control.** Python 3 checks all prohibited subsets of fewer than four elements of a two-bit choice space with shared coordinates.

```python
from itertools import combinations,product
words=list(product(range(2),repeat=2))
checks=0
for k in range(1,5):
    for B in combinations(words,k-1):
        pref=()
        for i in range(2):
            pref=min((pref+(a,) for a in (0,1)),
                     key=lambda u:sum(w[:len(u)]==u for w in B))
        assert pref not in B
        checks+=1
print("R145",checks)
```

Expected R145 15. This finite test checks only the conditional selection step.
