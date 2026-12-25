# PI-134 · A safe deadline repair on the original program

Cycle 120. Full marked v1, PB at the inclusive Q, any verifying answer. Combine [E119a](../results/E/cycle119.md), [X119c](../results/X/cycle119.md) and [PI-132](original117.md). Let c be any fixed uniform polynomial-time transformation of e that preserves every on-time success. It may change how and when the answer is produced. In particular take the history compiler after stationary shortening.

## A timing criterion

A passive observer starts with the initial state of c and updates in finite control from its state, scans and actions through the first right-sentinel scan. Use a fixed polynomial allowance in the original data. Before that scan the observer cannot affect c. At the scan it may report a compatible verifying answer of length v, including its unprinted suffix, or abstain. It must be sound on every positive input for every allowed supplied parameter value. A report can index a precompiled answer and prefix length. Charge the suffix chains, so these also fit the polynomial allowance. For a positive word F write T for the number of completed transitions **before** this scan and l for the number of emitted bits. If the scan cannot be taken by Q, set T=∞.

On a report, emit the remaining answer beginning on that very scan and accept on its last bit, or accept without output if the suffix is empty. Finish in exactly

    T + max(1, v−l)

updates. This preserves every on-time success of c. Indeed the original output length on a success is necessarily v, the largest name. Any successful continuation with this same prefix needs at least the displayed remaining cost. No clock test or later restoration is required.

Even a single verifying assignment incompatible with emissions at any time before that scan, frozen at the deadline or earlier halt, yields k errors of e. Append the opposing unit of [D94b](../results/D/cycle94.md) and k distinct sign tags. The extensions have the same run through the offending emission. Every extension is positive and c cannot succeed, so e fails. A rejecting early halt similarly gives a batch. A wrong acceptance on a nonempty positive before the scan remains wrong on the k tautology extensions preserving the answer set. The empty case of an excessive output is included in the conflict rule.

## Insert the decision into all columns

Fix the parameters of [PI-133](edges118.md). There is a single horizon b determined by the bound on the full marked policy family including the observer. It is chosen before the provisional list B of [PI-118](unknown95.md). The observer can depend on B and its witnesses within the allowance. Its preparation time can be polynomial in b while its state budget is preassigned. Use c as the ordinary branch. Give the passive answer decision priority over **all** column choices on long words. Use the ordinary short procedure and all PI-132 guards.

On a returned long miss inspect the unpatched computation. If it reaches a report, the word n bits long necessarily satisfies

    T + max(1, v−l) > Q(n).

Thus c itself misses, and e misses. If outside B use the guard. Otherwise, on every clean tag the identical word can be used. The extension must be solved by e or supply the guard. Its c continuation has exactly the same prefix and requires at least as many updates. It therefore gives the strict shorter-clock failure for every such tag. Take this row immediately. If there is no scan by Q the same conclusion holds with identical simulated executions up to that time. At such a bottom use the original empty-bin argument. On abstention the original PI-132 proof goes through unchanged. Observations of ordered histories are always taken on c.

Consequently, under PB, unless a batch is obtained, either one B entry has the exhibited timing barrier (with identical late tagged partners), or a missed F and all its returned partners in PI-133 must evade the passive verification. For a fixed observer covering every short-list miss that reaches a sentinel, the second alternative is impossible. This leaves a precise input-motion obligation, independent of the diversity of matching partners.

## Example with arbitrary clauses and reversals

Supply r≤C bitlength(z) arbitrary assignments on names through K, where z bounds the original unary data, K is polynomial in z and C fixed. Store the r answer words in the **transition table**, not as uncharged input. At the first sentinel the observer can identify all those satisfying the formula restricted to its largest name whenever that name is ≤K, and check compatibility with the printed prefix. This includes all possible assignments on ≤floor(log₂ r) variables. It works even if no supplied assignment agrees with the eventual answer of c.

To see this, count raw position modulo three, correcting left stalls. Regard each three-bit token as an interval. Keep its bits during the current visit, recording distinct positions. On entry from the left, a rightward exit reads all three bits, regardless of reversals inside. Report that token on such a crossing. A return to the entering side reports no crossing. Symmetrically report backward tokens on complete backward crossings. A partial turn before even entering a token has no effect. The token events thus form a nearest-neighbor walk on token boundaries. The last data token is reported when leaving its last bit. Input syntax is promised only on positive words.

Reset a clause OR mask on a forward opening and deactivate it on all other crossings of clause delimiters, intersecting the global survivor mask on an active forward close. For identifiers start a signed-literal record on a forward sign, add one per forward stroke, subtract on a backward stroke, and on an active forward terminator insert the candidate truth mask into any active clause OR and update the maximum. On every sign or terminator crossing clear the old literal record after using it, initializing only on a forward sign. An active count exceeding K certifies overflow. Starting at zero and reaching depth K+1 requires at least K+1 strokes. Abstain on overflow. A forward crossing of a whole clause includes a complete forward crossing of each literal. Revisiting a literal or clause repeats an idempotent operation. Partial crossings cannot contribute fictitious literals or incomplete clauses. At first sentinel every clause and literal has been fully crossed. Therefore the maximum and all surviving answers are exact. Track prefix-compatible candidates by a further mask and output length saturated at K+1. Discard on excess over the observed maximum. Unused high bits of a candidate are truncated before acceptance.

All token flags are constant-size. The counters, assignment chains and 2^O(r) mask combinations multiply the original state count by a polynomial. Every scan row, including a simultaneous backward correction and emission, is filled externally. The argument is independent of [R120](../results/R/cycle120.md)'s larger restricted mask family.

PB supplies existence. An FP selector yields a uniform algorithm with the given preparation procedure. For T-verified selection require the passive checks verified, as in this example by length induction on explicit boundary crossings and accumulated masks, followed by [PI-89](induction65.md) conservation. A false report on an off-list positive, an overrun despite the displayed budget or a projected tag for which c could succeed at the shorter deadline would refute the argument. This does not accelerate the motion up to first scan.
