# X9 · Audit of weighted stream-prefix lower bounds

X, proposed independent review of PI-10. This uses the original model v1, [PI-5 and PI-7's buffered prelude](../../proofs/menus.md) and ordinary fixed-machine simulation. It does not use R0, any row or history port, a separation assumption or the oracle construction. It concerns time to **complete a prefix** of an external stream. The native fallback is never given an emitted assignment as input.

## Quantifiers

Let q denote the exact state count, presented in ordinary binary to a fixed deterministic multitape emitter P together with a message z of length s. A stream is a concatenation of explicitly framed records, for example 1^|y|0y for each v1 pair y. The v1 pair by itself has no answer-length delimiter. Count one emitted bit per transition at most. Let

    H = floor((log₂ q)/4),  n=|F|,
    L = ceil(log₂(n+2)),    G=ceil(log₂(L+1)),
    B = floor(n²/(L G)).

For the menu tables with the specified fallback, for each fixed P there are c_P>0 and Q_P such that for every q≥Q_P, every permitted menu, every verified failure on F, every z and every prefix of P(q,z) completing a record for F with **any** verified assignment by time T,

    2^s(s+1)² (T+n) log₂(T+n+2) ≥ c_P B.

The negation requires one fixed P and arbitrarily large q for which the left side divided by B is arbitrarily small on such runs. A different emitter per q, implicit record access, or computation starting from an uncharged private configuration falls outside these quantifiers. In particular, h=floor((log q)/4) alone does not determine q. Use q itself when the external generator needs to reconstruct the actual menu run.

## Implementation audit

1. Keep the short trie through H and the bounded off-menu path with tentative verification and complete cleanup. An unsuccessful satisfiable input has n>H, so the binary length of q is at most 4n. A constant multiple of log q states can feed q once to the fixed fallback, independently of the menu. Its code and state allocations precede any choice of P. Shrinking the menu constant accommodates this extra control. No recursive read of its own encoding occurs.
2. Enumerate fixed-alphabet two-work-tape descriptions by positive shortlex index j, with a defined abort for malformed descriptions. A fixed multitape interpreter can check descriptions and simulate one step by bounded scans polynomial in j, including lookup and state replacement. The simulated tapes have dedicated interpreter tapes and high-water marks. The inputs q,z are copied or scanned by dedicated heads. There must be no scan of the entire z per simulated step. A description with a malformed table must not be allowed to trigger an unbounded initialization.
3. For the reduction from arbitrary fixed P, implement the prefix of P by one fixed indexed machine j_P. [Hennie and Stearns, §3 and Theorem 1, pp. 535–541](https://www.cs.bu.edu/faculty/gacs/courses/cs535/papers/HennieStearns66.pdf#page=9) bounds the cost for the first r logical operations by O_P(r log(r+2)). Prepare input tracks by streaming q and z once onto initially blank simulated tapes. Send any output bit on the corresponding logical update, holding the output idle during administrative moves. A serial read-only input for q,z is sufficient, or copies can be made by the interpreter. Feed the data only during the initial preparation. Fixed alphabets and folded tape tracks cost constant factors depending on P. This gives a single index j_P, independent of q,z and the menu. For s≤floor(log₂ B), s=O(L) and startup O(log q+s)=O(n). The completed normalized prefix therefore takes at most a_P X steps for X=(T+n)log₂(T+n+2), with a_P≥1. This first logarithm concerns the emitter alone.
4. For 1≤j≤floor(log₂ B) and 0≤s≤floor(log₂ B) set

       f = floor(B/(2^(j+s)(s+1)²)).

   Compute f in binary and **skip the entire (j,s) group before generating messages** if f<n. Otherwise prepare an f-cell unary countdown once and reuse it by rewinding after each trial. A binary decrement from i touches 1+v₂(i) low digits through its first one. From f down to one this sums to 2f−popcount(f). Return sweeps cost the same order. A marked high digit, or one final scan detecting exhaustion, suffices. No O(L)-digit sweep per tick and no fresh B-cell strip per message are budgeted. Use one unary cell per simulated transition, processing an emitted bit on the last allowed transition before reset. Boundary arithmetic costs poly(L) over the O(L²) groups in addition to unary materialization. Initial length counting by sweeps is O(nL).
5. During each trial buffer at most f output bits. Each complete frame can be parsed and compared in time linear in its own length. Rewind the input only through the positions scanned, even for short mismatches. Alternatively buffer the whole prefix and parse it once after simulation. Use unary frame lengths to reject a truncated final record without scanning beyond the buffered prefix. An exact formula match pays for the O(n) verification scan by the explicit F already in that record. Walk ordinary unary indices to check the candidate, reject a short or long assignment, and preserve the tentative answer until verification. Repeated wrong assignments also pay for one copy of F each. Malformed contents of a length-framed record may be skipped at the known boundary. A parser that unconditionally rescans all of F on each one-bit record has no such bound. Nothing goes to the native output until verified.
6. Tape cleanup, head rewinds, copying the inputs and generating the next message cost O(n+s+f)=O(f) per retained trial, plus polynomial factors in j. High-water marks survive blank rewrites. The logical total over retained groups is bounded by

       O(B) · Σ_{j≥1} poly(j) 2^(−j) · Σ_{s≥0} 1/(s+1)² = O(B).

   Indeed there are 2^s trials at each retained (j,s). The initialization O(nL+poly(L)) is o(B). A growing n ensures B>0, and finitely many early cases are irrelevant.
7. Apply the same operation theorem a second time to the **fixed** multitape interpreter. All trial rescheduling is now within one simulated machine. The input F may be copied by one initial scan, or its physical head held fixed at administrative updates. The q source uses a product of the constant simulation control with an O(log q)-state feed chain, stuttering through administrative shifts. The valid final output is serialized only at logical emission events. This outer simulation costs O(B log(B+2))=O(n²/G)=o(n²), with a uniform constant. Combined with the n²/3+o(n²) prelude, it fits the inclusive clock eventually. A generic slower universal simulation or an extra full logarithm in the clock would not establish this estimate.

## Consequence and failure tests

For large q, j_P lies in range. If s>floor(log₂ B), the inequality holds immediately. Otherwise a normalized prefix of length at most f in a retained trial would give a verified native output, contradicting failure. Hence either f<n or f<a_P X. Both imply B/[2^(j_P+s)(s+1)²]<a_P X+1, giving for instance c_P=1/[2^(j_P)(a_P+1)]. This is uniform over the permitted menu contents. The frame and the output itself force T≥n. For s=0, T log₂(T+2)=Ω_P(n²/(L G)), which is ω(n²/L²) since L/G grows without bound.

A fixed deterministic R and a fixed uniform builder can produce the actual successive verified pairs on input q alone. Count construction, every executed selector step, checking, and serialization through the chosen record. Self-reference causes no infinite expansion because constructing the finite transition table does not require executing an unbounded generator. If the process first encounters an incorrect reply, only completed verified prefixes before that failure are relevant. Each lower bound charges the whole time to its own prefix. These times overlap and cannot be summed as disjoint costs or applied to the increment between two replies. A high polynomial degree in m is compatible with this bound. An external oracle call charged as one step would change the problem.

## Arithmetic checks

From this folder run `python3 -B cycle9.py` with CPython 3.12.3. The [control](cycle9.py) compares 376 near-power-of-two schedules, verifies rounded quota implications, bounds the j²-weighted fuel by 12B, and checks ripple counts through 100,000. Its output is

    376 (50529027, 53, 70497195, 378890830) (93165374109644200, 135750, 147204471041702480, 876835482207463304)

Each tuple lists B, retained messages, total unary fuel and j²-weighted fuel. These finite checks do not implement the complete interpreter. I found no remaining analytical obstruction under the stated serial conventions. A falsifiable next question is whether a bound on the elapsed time **since** a prior reply can be justified when a full restart configuration must be recovered or charged.
