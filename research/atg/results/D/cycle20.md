# D20 · Polynomial candidate lists, independent audit of PI-22

D, revision 1. The argument passes with a simultaneous restriction, explicit terminal destinations and parameter margins below. This tests the extension of [D19](cycle19.md), [PI-14](../../proofs/locality.md), [PI-16](../../proofs/criticality.md) and [X14](../X/cycle14.md). The theorem is a lower bound against a restricted list in v1. No P versus NP assumption is used.

## A sufficient parameter range

Fix 0<δ<1, 0<η<min(1/42,δ/4), constant circuit depth and polynomial size bound. One conservative choice for η is δ/100. Put w=⌊log₂ q⌋, h=⌊w/4⌋,

    K=⌊q^η⌋,  H=⌊q^(6η)⌋,  N=⌊m^(2−δ)⌋,
    W=2^⌊(log₂ q)/2⌋,  t=⌊log* W⌋,  b=⌈log₂(K+1)⌉.

For every sufficiently large q and every list of K AC⁰ candidate prefixes of length 3N+1 some valid q-state table has no witnessed failure of formula length ≤N offered by the list. The switch may be arbitrary. A contrary family would cover every valid code at unbounded q under the fixed bounds. Only the prefix bits are used, and no individual candidate is required to be correct. Ignore trailing garbage beyond a complete V-valid pair. This only enlarges the available choices.

## Short addresses and the exact clock

Use the hidden trie in D19, with one logical b-bit child slot for (n,j,i,x), for the n-bit text, prefix length j, representative i including a dummy root, and next input bit x. Store one logical leaf bit per (n,i,answer position). There are O(H²K) logical slots, no M factor. The maximum variable index M is a continuation parameter in physical copies. Edit a slot in all its copies together. Use the least V-valid exact match at the leaf or route through V-valid entries throughout. All these tests are AC⁰ on the original f, the concatenated K short prefixes. In particular the complete runs of the unary token 100 have boundaries at the sign and terminator tokens. The nearest clause closer and the witness bit at the run length can be selected by parallel interval and equality tests. Include adjacency, end and first-token checks.

Each child slot has one independent chain of t uniform permutations and a table of independent uniform b-bit terminal words. A leaf slot needs one terminal bit. At an endpoint jump to an aligned 2^b-state interval sharing high destination bits for the appropriate (n,M,j+1) continuation. The low bits **are** the terminal child word. Missing child 0 and excess indices reject. This works for every randomly unedited payload and every edit. A valid child state chooses the next bit's chain or the leaf. Thus there is no serial b-step decode for every input bit. Such a decode at b=Θ(w) would require a separate constant-factor clock proof at n=h+1. The leaves emit M selected bits in order, or buffer them under a linear verification check. Reading the actual input, retaining n and M, rewinding and following the chains costs O(n(t+1))=o(n²) on h<n≤H. Do not initialize all H slots in this path. The short trie through h remains unchanged.

The aligned blocks, including padding, cost O(H³K) states when shared by continuations. Even a loose budget O(H³ K W(K+t)) for physical copies and routing is q^(1/2+20η+o(1))=o(q). This includes M copies and ample room for counters. A permutation jump destination bit is the OR over the appropriate fixed subset of a one-hot row. Child word bits are literals. Repeated wiring, integer constants in the state layout and high tags do not increase the depth with q.

## Stability, with polynomial losses included

For each slot, condition on all other slots and the long bank. The input chain and its terminal words remain independent. Form f on the original table and g after all earlier edits, using original target values and the earlier advised endpoints. Each is polynomial-size constant-depth. There is no composition of a growing sequence of new f evaluations. A step changing the response prefix implies its endpoint is on the list of rows where some XOR mask changes f or g. This is the same set inclusion as D19. The mask actually used can depend on the payload, so take the union over all ≤2^b≤2(K+1) masks.

For each fixed mask, write each terminal word as a uniform base toggled by an independent bit times that mask. Condition on the bases and matrices. The [criticality estimate, Theorem 1](https://williamhoza.com/teaching/autumn2024-circuit-complexity/switching-lemma.pdf#page=1) bounds expected sensitivity per output in the toggle variables by poly(w), uniformly in all fixed data. Average over bases. The resulting bound on expected list size is

    M₀=O(K² H poly(w)) = q^(8η+o(1)).

Use a deterministic upper bound M₀≥1. This is no longer polylogarithmic. In the [X14 relabeling proof](../X/cycle14.md) the false accept probability is ≤M₀/(W−1), and true accept probability is the endpoint hit probability. The list sees the relabeled chain only, with other advice independent of it. If the hit probability exceeded M₀ w⁵/W, take an OR of ⌈W/(M₀ w²)⌉ independent tests. Its true miss is ≤exp(−w³), its false hit O(1/w²). Follow by AND of W² independent ORs and OR of W² independent ANDs. The error exp(−Ω(W²)) beats (W!)^t promised inputs. The circuit after fixing coins is still polynomial size in W because q<4W². This contradicts the [PMM extension of Rossman's bound after Theorem 1.6](https://eccc.weizmann.ac.il/report/2024/107/download/#page=6). For any fixed composed depth the range constraint d≤log t holds eventually.

Union over O(H²K) logical edits bounds the probability of **any** prefix change by

    O(K³ H³ poly(w)/W) = q^(21η−1/2+o(1)) = o(1).

Do not union over physical copies. They change simultaneously. No endpoint test used correctness of any response.

## Long banks and simultaneous restriction

Set T=⌈w²⌉, p=w^(−A), U=⌈T/p⌉. Measure the maximum depth D and polynomial size exponent **after** composing serialization, one parallel replacement map, candidate evaluation and any flags. Choose fixed integer A>D+3. No chosen parameter here feeds an unbounded-depth predicate into the circuits. Each truth-table row of the length-specific arithmetic is fixed independently of the random variables. Fixed σ denotes the original short parameters, so the endpoints used in an edited code are constants for this step.

Restrict all long coordinates **jointly**. For fixed σ the original and edited output bits and flags are circuits on this one space. Their count O(KN) is polynomial and criticality gives total failure exp(−Ω(T log w)). Per-bank restriction while leaving the other banks fully arbitrary would not justify a joint decision path. For each bank and H<n≤N retain PI-14's dimension O(√n) with field width ℓ=2w+4. Use

    l=⌈C₁ K U (H+⌈√n⌉)/ℓ⌉,    S(n)=64ℓl.

There are ample evaluation points since l<2^ℓ. Every nonzero word has weight at least S/8. A union over all K banks, n and 2^O(√n) words gives probability o(1) of any word retaining fewer than pS/16 stars, by the binomial lower tail and pS=Ω(C₁ KT(H+√n)). Take C₁ sufficiently large for the pin count. For the total memory and the long time ratio respectively,

    K S(N) ≤ q^(8η+o(1))+q^(1+2η−δ/2+o(1)) = o(m),
    K² U √n (H+√n) poly(w) / n² ≤ q^(−η+o(1)).

Each bank fits its own Θ(q/K)-state address tree and Θ(m/K) payload capacity. Even K separate O(2^⌊w/3⌋) suffix dictionaries and K poly(w) fixed controls fit. The O(H³) short-control overhead is also o(q). The long time estimate includes generating only O(√n) coefficient bits and rescanning field groups. Enlarge the evaluation length alone. All malformed streams must have bounded cost before trying the next proposal, and verified output must be delayed. See D19 for those safeguards. Both strict inequalities on η matter for these estimates and for the union over short edits.

## Probability order and conclusion

Draw σ and the joint restriction, then fill stars uniformly. The original logical point is uniform. The restriction and support estimates hold uniformly for fixed σ. The edit-stability estimate holds on the original joint law. Their intersection has probability 1−o(1) by addition of error probabilities. Do **not** condition first on edit stability and then apply criticality to an assumed product law.

Fix a good restriction admitting one stable filling. Pin paths of the original and final edited short prefixes there, costing O(KHT) bits. This locks all edits, and every eligible short candidate succeeds. Apply D19's successive lexicographic construction on the residual cube. Each minimum must range over all eligible long completions among untreated candidates, not just actual failures or switch choices. At a chosen length n the total star cost in any unfrozen bank is O(KT(H+√n)) by nondecreasing minima. The pS/16 slack leaves surjectivity. Freeze only the current candidate's bank after setting the stream. Earlier banks are disjoint. The final edited table is uncovered.

The optional counting argument of D19 also yields uncovered mass ≥2^(−o(m)) in the original law. The preimage cost is O(H² K b)=q^(13η+o(1)) overwritten bits. The paths and rank conditions cost O(KT(H+√N))=o(m). Count all compatible bank fillings at every branch. Mere existence of a stable original point would not imply high-probability noncoverage. On the unedited family the fixed positive-unit challenge in D19 reaches either rejection or one leaf with independent uniform bits, so its coverage tends to one.

**Status.** Mathematical audit of the stated list construction. The conclusion is about the specified explicit prefix and bounded horizon. Neither general polynomial time nor arbitrary longer outputs are excluded.
