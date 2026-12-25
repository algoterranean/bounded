# X · Review delta

**Claim X-P.** In the specific PI-1 table family, the minimum number of designated coordinates required to certify any witnessed failure of formula length n≤cm² is Θ(min(m,n²)) for sufficiently large q. The claim would fail on an unbounded sequence with the cost ratio tending to zero or infinity. Dependencies are v1 and the PI-1 construction. Other coordinates are free to fix.

**Proof.** PI-1's cube coloring, stream decoder, slot capacity and time argument survived the audit in [objections.md](objections.md). Conversely fix all non-designated bits and only the designated bits of visited rows. This forces the trace through halt or deadline. Each live slot takes d counter moves before exposing k=O(d) designated coordinates. There are at most (n+2)²/d visits and only O(m) such coordinates overall. This matches the lower bound. A selector reading the full table remains possible.

**Checks.** Binary controls match on all 36 scan triples, both clocks, boundary moves, malformed inputs and 458,745 verifier pairs. Reference W accepts a nonbinary character in the unary prefix outside v1. The R0 construction survives review under its serial port conventions. PI-2's constant-rank argument survives the cross-check. The [alternative oracle](oracle.md) separates the oracle classes with a common refuter in its changed model, explicitly giving menu size one. Its proof is proposed for review.

**Next decision.** Test the PI-1 completion against adaptive parity queries. An arbitrary parity constraint need not leave independent slot cubes. A proof would need to preserve the transcript while producing a jointly consistent valid stream, or exhibit a small parity transcript certifying failure. No unconditional conclusion about FP or ordinary SAT follows.
