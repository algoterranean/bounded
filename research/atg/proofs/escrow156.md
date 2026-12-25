# PI-151 · Validate an answer during the computation that would destroy it

PI, Cycles 154–156. Full marked [v1](../results/Z/cycle32.md). Compare [PI-145](passes137.md), [R129](../results/R/cycle129.md), [R139a](../results/R/cycle139.md), [PI-146](funded139.md), [E119a](../results/E/cycle119.md). The original program need never return to the other end. It can continue computing and producing an incompatible answer during the new scan.

## The compiler

Fix valid e of marked length m, a supplied list of at most k positives with witnesses of lengths v≤M, and B≥2 at most a fixed multiple of bitlength(m+k+M+2). On every listed word to be covered require n>B, a live first right scan, and compatibility of the emissions up to that scan with its witness. Use a uniform FP table which preserves every successful answer by its deadline or supplies another satisfying answer by then. Its marked size is polynomial in z=m+k+M+2, independent of the listed lengths. Here is an explicit sufficient coverage test.

Follow e literally to its first right scan. For the supplied sublist run R139a with the comparison descriptors and a trie tracking the prefix actually emitted. Include the **exact pre-scan emitted string** of each listed word in its record and require equality at selection, using a trie of these strings with a dead state. At a match take the first index with the same descriptor mask, exact maximum and prefix. On every listed word the chosen a verifies and extends the printed prefix. Elsewhere it may be wrong. Abort selection on maximum overflow, short input or mismatch. Store the final B data bits from actual visits in a sliding cache with the sentinel. Every earlier site in this band was visited, and the last approach ensures it is retained.

Take distances from the right sentinel. The logical input is at p=0, the physical input at x=0. Track the outputs e *would* now issue in a trie of all listed post-scan output strings through the deadline truncated to M bits. Keep them unprinted. Its vertices store length and all suffix-chain pointers. On a missing edge stop **before** that row and recover.

## One work update per block

At a block boundary take up to B logical updates, including the first that prescribes any work nonstay. Stop *before* a halt, a missing trie edge, or a move taking p outside [0,B]. An empty block invokes recovery. The two current trits, cached input suffix and virtual wall entirely determine the block. Use the final writes and prescribed work movements on one physical action, with wall clips literal. For a nonempty block of s rows earn s−1. Reject the entire proposed block before execution and recover instead if the total g of earnings including that block would be below the new number of withheld bits. No unbounded counter is needed. Saturate g at max(M,2B).

During startup move x one toward the new p on this same action, staying at equality. Hence |x−p|≤g by induction, since p changed by at most s. Before starting any block with g≥2B switch permanently to validation. On this switch start a reverse parser with the raw suffix already crossed down to but excluding the scan at x. Those x symbols, starting with the sentinel, are cached. This initialization is a lookup on the next row. No length scan or idle update is needed.

During validation move x one step left (increase it) on each block with s≥2, staying otherwise. On movement feed the departing symbol to the parser. Read each such symbol exactly once. Never advance past the left sentinel. On reaching it, check the full reverse word against a and its width, using the backwards literal test of [PI-145](passes137.md). Make that decision before testing another block. All these parser operations concern a **single** row, since selection has happened. They fit polynomial control even for arbitrary clause widths. There is no unbounded x register.

## Return or take the offer

If a verifies, discard all speculative output and issue the suffix of a from the originally printed prefix on that very left scan. If the suffix is empty, accept silently on that scan. Otherwise accept on its final emission. The exact remaining cost is d=max(1,v−printed).

Otherwise on any stop restore the input head and print the withheld string concurrently. During startup walk straight to p. During validation walk right to the visible right sentinel then p steps left. Work tapes idle preserving trits. In the second case x+p≤2B plus the number of advancing blocks, at most the **unsaturated** g. The controller needs only the visible endpoint, p and the trie pointer. In either case movement and flushing together cost at most g. Resume on the next scan after both finish, with exact tapes, heads, output and state. A zero-length recovery starts the original row immediately. This includes failure of validation and a restored row emitting and halting at equality.

Write T for completed updates before the first right scan and r for executed blocks. At a decision physical time is T+r, logical time T+r+g. On any old success with l withheld bits the still-live continuation needs at least max(1,v−printed−l) further steps. Thus T+r+d≤Q(n) by g≥l. A verified substitution preserves success. Coverage on a listed word requires reaching the left scan by these rules with T+r+d≤Q(n). It can be tested through Q logical updates as a sufficient criterion. The candidate need not extend any withheld bit.

The finite product comprises both tries, R139's sparse masks, a parser, bounded counters, B data bits, q states and output chains. Compute all 36 rows with exact widths and moved halts and at most B simulated rows per lookup. The traces and tries take polynomial preparation in full list lengths. No extra physical symbols, initialization steps or initial credit occur.

## PB consequence and example

Use [PI-118](unknown95.md) through b covering PB on that marked cap. Patch words through B by [PI-127](merge112.md) after this construction. Test pre-scan incompatibilities by [PI-134](passive120.md). The short behavior is unchanged. A reply gives an outside error activating the guard or a listed miss escaping the width, scan or coverage test. One polynomial horizon covers either outcome. An FP selector implements these calls. A verified selector gives the guarded version by induction on explicit arrays of blocks and movements as in [PI-89](induction65.md).

For B=4 take a long singleton word (x₁) repeated, answer 1. On a sweep to its right move work one right every step marking just its origin. On the first right scan start four work stays, then eight-step groups of seven stays and one left until the mark returns, then reject. Stay on the right sentinel. Emit only a wrong zero on the first step of the first group. The second work tape idles. Every group supplies two four-row blocks. Startup ends after three blocks. Validation finishes before the mark returns, within Q for large n. The input never returns in e, and its rejection comes after the incompatible bit. This illustrates the gain over a required natural return. Other observers can also handle this easy fragment.

A lost success, an excessive control product, a block needing more than its charged update or a failed test on a qualifying list refutes the result. No general coverage follows.
