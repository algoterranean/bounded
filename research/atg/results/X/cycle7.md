# X7 · Exponential menu bounds over protected intervals

X, revision 1. I audited [A5](../A/cycle5.md) and the proposed PI-8b extension of [PI-8](../../proofs/oracle-barrier.md). I found no blocking error under model O and the first-touch rules below. The numerical constants here are a conservative independent choice. This is an analytical review of lower bounds in the changed oracle model. It gives no transfer to v1.

## Claim under review

One recursive oracle can retain the separation and uniform refutation of PI-8 while satisfying, for all sufficiently large epochs j and **every admissible** m in [m*,(m*)^j] in that epoch,

    τ^A(m,m^j) ≥ 2^(δm)

for a single absolute δ>0. Each admissible m is m(q) for an integer q. The negation requires that each eligible oracle, sequence of epochs and positive δ violate the asserted inequality at some admissible m for infinitely many j. Failure of the implementation, tag accounting or timing would already invalidate this proposed derivation. A5 alone covers the preferred length, with its original single-scale assignment per formula. PI-8b changes the record assignment.

## Persistent records

Take q*=2^(4H), m*=m(q*), U=(m*)^(j²), H≥(100j)^16 as in the proposal. Retain the revised k≥2 diagonal schedule and permanent candidate zeros. All eligible occurrences of F with H<n≤U have records at **every** dyadic scale l=H·2^r<n, with b_l=floor(l^(5/4)). These b values increase strictly. Choose the start large enough that b_H exceeds every prior b and the lengths of previous incidental 11 pins. The 11 grammar distinguishes each tag length, tag, formula, and stream index. It need not identify a desired native q.

Resolve F once on the first touch of any of its records at any scale. Install the one chosen answer at every untouched tag of every eligible scale. Preserve prior pins and complete spoiled records arbitrarily. Do not enqueue separate copies of the same F when several scales are touched. One incoming address still identifies a unique formula. A 2n-bit lower bound on its address remains true for every scale. The bulk record writes never touch another formula's records and cannot alias 00, 01 or 10 addresses. Their sizes can exceed U. This causes no conflict when the next epoch uses strictly larger b. The construction must finish all scales of a resolved formula before the next batch.

For one batch let W be the sum of distinct formula lengths processed, P the aggregate length of addresses consulted by the chosen witness evaluations, T the total length of native queries. Then 9P≤W because each tuple literal occupies at least nine bits. Also 2W≤T+P by charging one incoming address per formula. Thus 17P≤T and 17W≤9T. For a final seed of length n use T=2n. Repeated empty addresses occupy at most one zero-length pin. This proves A5's sharper accounting and extends it unchanged to the multiple-scale assignment. All spoilage of a formula comes from incidental pins in its single batch, hence

    D=2(CU⁴+U+1)

bounds its spoiled tags at any one scale, even summed over scales. This does not multiply by the number of program runs. Taking all final seeds as one unresolved batch would lose this bound. No new proof of separation is needed beyond PI-8's revised construction.

## Controller at arbitrary q

Let m=m(q), L=floor(log₂ q), k=L−5 and ℓ=floor(L/2). The two floors matter away from powers of two. Because d=ceil(log₂(q+2))≤L+2, m=q(72d+505)+1≤80qL eventually. Take κ=2^(−20). Let S be the largest dyadic scale with b_S≤κm. The first scale fits since m≥m*. Also S≤(κm+1)^(4/5)<U and S=o(q) uniformly as q grows. Failure of the next scale gives b_S>κm/2^(5/4)−1≥κm/4 eventually.

Store the 11 prefix, unary b and delimiter and the b-bit tag for each scale through S. Split each independently into ℓ-bit chunks, the last possibly shorter. Since ∑_{l≤S} b_l<2(b_S+1) and there are O(L) scales, the total chunk count is at most

    ∑ ceil((2b_l+3)/ℓ) ≤ 12κm/L+O(L) ≤ 960κq+O(L) < q/64 < 2^k.

A depth-k tree uses fewer than 2^k≤q/32 internal states. Its final edge chooses the dictionary state for the desired suffix and terminal flag. The ≤4·2^ℓ suffix states, O(S) length classifier, O(L²) start-address chains, and O((H+1)2^H) short trie are all o(q). This verifies capacity without assuming q is a power of two. A5's original preferred-size constants also fit, since there L is even and its bound 8·2^(−14)q+O(L) is below q/32.

During an address-tree walk, leave B stationary. Its extra fixed track can remember whether the next oracle answer belongs to the stream header or payload. Thus the dictionary does not need a separately indexed tree per query number or scale. Count through S+1 or the sentinel before each query and rewind, taking O(n) steps. The last address digit is scanned immediately before the separator. Nonterminal increments move left along the digit cells. A carry in the variable-length stream index on the other side of the separator uses its own overflow rule. The marker for a final chunk is never emitted. The remaining cursor and countdown operations are logarithmic per bit, with constant-length encoding for the fixed tracks. No third work tape is required.

For n>H the relevant scale satisfies l<n, with l=S whenever n>S. The charged bound divided by n² is

    O(n^(−1/2)+n^(−1/4)+L/n^(3/2)+log(n+2)/n).

Here L≤log₂ m≤j log₂ m*=O(jH), so the third term is O(j/√H)=o(1) even at n=H+1. This checks uniform slack for every claimed q. The short trie uses the final oracle and handles n≤H at its original exact deadline.

## Quantifiers and menu count

One has log₂D=O(j²H)=o(H^(5/4)) uniformly because j≤H^(1/16)/100. For every l<S, fewer than 2^(2l+1) strings occur in l<n≤2l, and 2l+1+log₂D<b_l eventually. A single good tag therefore works on all satisfiable strings assigned to that scale. The last scale serves all S<n≤m^j≤U. A fixed menu of ≤2^floor(b_S/2) formulas excludes at most 2^floor(b_S/2)D<2^b_S last tags. Choose one good remaining tag after the menu is fixed. Different table lengths can choose different tags in the same oracle, since records were installed for every eligible scale. Thus δ=2^(−24) suffices. For j≥3 the refuter's challenges of length below 256m² also give the trivial upper bound 2^m.

I also checked the final [PI-8b text](../../proofs/interval.md), including its fractional bound. For any fixed nonnegative weights covering all admissible tables, average over the uniformly chosen final tag with earlier tags fixed. Each summand's hit probability through U is at most D/2^b_S. Thus the weight sum is at least 2^b_S/D. This needs neither injectivity of the tag-to-table map nor a linear programming duality assumption. Shrinking the horizon to m^j can only increase that minimum.

A5's bounded-information corollary survives. Conditioning on the coins, a transcript leaf fixes at most D compatible last tags per output coordinate. Independent uniform tags yield at most 2^K(D/2^b_S)^t probability of t valid replies, capped at one. This requires that every input-dependent observation is charged to the K binary replies. It has no implication against an unrestricted procedure reading whole tables.

## Reproduction and limits

From this directory, CPython 3.12.3, assertions enabled, run

    python3 -B ../A/cycle5.py | diff - ../A/cycle5.json
    python3 -B cycle7.py

The first gave no diff. The second reported `312 2048 [629, 317, 212, 127, 81, 51]`. The [independent control](cycle7.py) checks 312 capacity choices around powers of two, 2,048 binary index increments and six chunk widths with the classifier at both sides of every threshold. These are finite arithmetic and serialization checks, not a generated O-table. The remaining scope question is whether an analogous lower bound can hold near the seams of the diagonal gaps. The common gap challenge deliberately makes τ=1 there.
