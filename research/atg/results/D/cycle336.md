# D336 · Sparse short-error envelopes without any clock slack

Cycle 336, D. Dependencies [Z315](../Z/cycle315.md), [D94a,b](cycle94.md), [D319](cycle319.md), [L314](../L/cycle314.md). Native marked v1: all 36 rows, physical one-bit input moves, true work origins, arbitrary verifying output, append at most one bit per update, inclusive Q(n)=(n+2)^2. The new sufficient premise tolerates short failures, not only actual success on every short positive formula. It is still an additional quantitative native assumption, not a consequence of P≠NP.

## 1. Many short extensions amplify any early prefix conflict

Fix an ordinary valid native table e, and positive raw formula F of length n with a verifying answer a of length m (the greatest literal name of F, or zero for the empty conjunction). Let p be the output emitted through actual update n+1 on F, frozen on halt. If p is not a prefix of a, one of the following holds.

* There is an index j≤min(|p|,m) at which p_j≠a_j. Append the signed unit forcing x_j=a_j. Extend the existing answer trivially.
* There is no such disagreement, but |p|>m. Append a unit at fresh name j=m+1 forcing x_j=1−p_j. Extend a by that new bit.

The extended formula is positive in both cases. In every verifying assignment on it, position j exists and has the opposite bit to p_j. D94b proves that the actual run on every such extension is identical to that on F through update n+1: from the left sentinel the head scans at most the first n raw bits in those updates, and cannot see F's right sentinel yet. Physical work states and output are identical by deterministic rows. Thus it emits the wrong irrevocable prefix bit and cannot ever be a success, including if it halted early. The extension need not make e reject; all possible accepting answers are nevertheless invalid.

For each h≥0 append additionally h name-one tautological clauses, all positive under every extension, encoding arbitrary h-bit strings by choosing between the token orders (x_1∨¬x_1) and (¬x_1∨x_1). The two distinct raw clause words have common length 24. The forcing unit has length 3j+12, j≤n+1. The entire family consists of 2^h distinct positive raw words of one common width ≤4n+15+24h, each an actual genuine miss of original e. Their verifying answers are the explicit extended answer above. No physical transition of e is modified in this amplification.

Let R≥128, r=⌊R/8⌋, B≥0 and h=⌈log₂(B+1)⌉. Suppose h≤R/64, and the total number of *distinct positive raw formulas* missed by e at widths n≤R is at most B. Then every positive raw F of length ≤r and **every** verifying answer a is prefix-compatible with e through n+1. Otherwise the above family would have 2^h>B genuine misses each of width ≤4r+15+24h≤R (indeed ≤7R/8+15), contradicting the counted premise. This handles B=0 and n=0 as well, with h=0 and fresh j=1 if needed. This is a condition on the actual number of raw words, not on the number of witnessed pairs, tableau encodings, or returned H replies.

## 2. Short-solver patching from sparse actual miss support

For the same R, B and e, let the dictionary contain all distinct positive missed raw words of length ≤r, with one ordinary verifying assignment per word. The preceding lemma guarantees compatibility even with an arbitrary choice of verifying answer for each dictionary entry. The dictionary is a finite object of total encoded bit size L=O(B(r+1)+1), since the witness length never exceeds the raw width. Its existence is an external nonuniform finite fact; no SAT solver or polynomial-time procedure finding all such dictionary entries is assumed.

D94a now gives a genuine native table S_R with O((q(e)+2)(L+2)^3) states up to fixed polynomial serialization overhead, solving all dictionary entries by the original inclusive deadline and preserving all original unlisted successes at their exact deadline. Its scan/virtual-input synchronization and suffix patch use the existing two work tapes and match actual output on unlisted successful words; there is no extra scanner/rewind charge for those words. Therefore S_R solves **every positive input of raw width ≤r** within its unchanged native clock Q(n), without any time slack. It may have new misses outside that range only insofar as e already missed there. No efficient generation of S_R is inferred from existence of e or the miss-count bound.

This patch is stronger than the D94d blacklist projection for this premise: the latter generally uses padded runs whose misses need not remain below the intended width. Here the counted short-error hypothesis first ensures direct D94a compatibility using the many short forced extensions; no outside-width appeal is needed.

## 3. Weaker sufficient envelope for the parity-theory conditional bare L⁺ nonproof

Fix rational 0<α<1. Suppose there exist arbitrarily large R and actual ordinary valid native tables e_R with q_R states, each missing at most B_R distinct positive raw words of all widths ≤R, with

    log R / (log(q_R+B_R+2))^α  → ∞

along that family. In particular log(B_R+2)=o((log R)^(1/α)), so h=⌈log₂(B_R+1)⌉≤R/64 for all sufficiently large R. The patch in §2 gives actual S_R with full-clock success on every positive raw word of width ≤r=⌊R/8⌋ and q'_R=poly(q_R+B_R R+2) states. Thus

    log(q'_R+2)=O(log(q_R+B_R+2)+log R),
    log r / (log(q'_R+2))^α →∞.

The last assertion uses α<1 as well as the displayed assumption. Z315 applies with the new cutoffs r→∞, giving an unconditional-about-truth **conditional nonproof**:

    V⁰(2)+Bα ⊬ L⁺,

under the sparse-exception envelope assumption. With P≠NP (or standard truth of L₂), soundness also excludes a proof of the negation, yielding conditional independence in this parity-based intermediate theory. The theorem gives the corresponding V⁰+Bα conclusion too, which is already unconditional by E316. It preserves the full unchanged Q(n), not a padded or relaxed runtime. It does not give any new bare negative L⁻ nonproof.

The condition is formally more permissive than Z315's all-short-success envelope (the latter uses B_R=0). For instance polynomial or exp(O((log R)^c)) bounds on both q_R and B_R with cα<1 would suffice, on any unbounded sequence of R. A per-width bound B'_R can be used by taking B_R=(R+1)B'_R. No such asymptotically sparse native family has been constructed for all SAT in this note. In particular P≠NP, NP⊆P/poly, or correctness on a large *fraction* of short formulas does not establish this premise; the absolute missed raw-word count and state scale are crucial.

## 4. Quantitative converse for short miss counts, conditional on a stronger-theory proof

Suppose the proof of bare L⁺ in V⁰(2)+Bα actually existed. By Z315's converse there is some ordinary c>0 such that all sufficiently large cutoffs r require q'≥exp(c(log r)^(1/α)) for every valid table solving all their positive raw inputs within full Q(n).

At width R let e be any valid q-state table and let B be its actual count of distinct positive misses through R. If h=⌈log₂(B+1)⌉>R/64, B already grows exponentially in R and exceeds exp(c₁(log R)^(1/α)) for every fixed c₁ at sufficiently large R. Otherwise §2 applies and gives q'=poly(q+B R+2). Comparing state lower and upper bounds gives constants c₂>0 and R₀ such that **every original actual table** at every R≥R₀ satisfies

    q+B+2 ≥ exp(c₂(log R)^(1/α)).

For example, reducing c₂ to c₂/2 and increasing R₀, any original table with q≤exp((c₂/2)(log R)^(1/α)) must miss at least exp((c₂/2)(log R)^(1/α)) distinct short positive raw words. The constants depend on the putative proof, α and the compiler bound, not on e or R. This is a finite **state-size/short-error-count tradeoff**, conditional on the stronger theory proving L⁺, not a known unconditional finite solver lower bound. It sharpens Z315's all-correct state bound to allow a large explicitly charged number of failures. It does not show their fraction among positive formulas is large.

## Scope and finite controls

The construction is nonuniform and existential, uses exact semantic miss counts and actual satisfying witnesses, and does not acquire these lists via the actual fixed D. No implication for PV₁, NoRef₂, full V⁰(2) or TV⁰ follows. No independence claim follows merely from sparse-error behavior on one component of an input grammar or any special positive family. This note's new contribution is amplification of early incompatibility into exponentially many equally short raw misses, followed by exact dictionary patching. It leverages both the unary variable/answer format and fixed-width tautological ordering in native v1.

[Finite Python control](../../experiments/sparse336.py) tests the raw compatibility-conflict extension construction on actual marked v1 tables, equal-width distinct positive extensions and exact miss verification. D94a and Z315 already have separately recorded finite controls; those tests are not a proof of the new asymptotic premise.
