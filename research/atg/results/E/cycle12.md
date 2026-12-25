# E12 · Restarting after earlier work

**Claim, revision 1.** E for independent review by X. On the unmodified [PI-10](../../proofs/replay.md) tables, for every fixed deterministic multitape generator P and fixed predictor D below, there exist c>0 and q₀ such that for every q≥q₀, legal menu, verified failure on F of length n, and any frame-aligned generator interval of t steps completing a frame for F with **any** satisfying answer,

    (t+τ) 2^S (1+S)² ≥ c n²/(L² G),     L=⌈log₂(n+2)⌉, G=⌈log₂(L+1)⌉.

A frame-aligned interval starts with no unfinished output frame and ends on completion of the indicated frame. It may cover other complete frames too. Prior computation and starting tape contents are arbitrary. P has one unit-speed head per tape, fixed finite alphabets and append-only output. D predicts one symbol at a time given bin(q), P's starting control state, the requesting tape number and earlier requests with their correct answers. Its own total time τ through these predictions is charged. Constant blank predictions can be built into the simulator. There are no free positions, elapsed clock, advice, tables or ports. Negation requires one fixed P,D with arbitrarily small ratios of left to right without c along unbounded q. No separation or R0 is assumed.

## Which incoming cells count

Use bilateral relative coordinates centered at each starting head. Fold each bilateral tape onto two tracks with an origin at that starting head, using constant time per step. Physical walls are flags in the original symbols. A blocked move is an effective stay computed using that flag. Include input tapes, endmarkers and wall flags in the simulation. Complete impossible scan combinations arbitrarily to obtain total finite rules. Absolute head coordinates are unnecessary.

Initially each relative cell stands for an independent unknown incoming symbol. Maintain there a unary function of this symbol, initially identity. At a step consider the finite table of the transition on all possibilities for the scanned unknowns. If control, effective moves and emitted symbol are fixed and every cell update depends only on that cell's own unknown, store the resulting unary functions and proceed. Otherwise select the first variable affecting a global action or another cell's update, in a fixed tape order. Request its **original** symbol, substitute it to make its current cell constant, and repeat the test. At most one request per incoming physical cell is ever needed. This skips blind erasures, preserves local transforms even through repeated visits, and charges real cross-cell dependence. The symbolic rules cost constant time per step for fixed P. On the true initial values they reproduce the trace by induction. Wall information matters only if exposed, and then it is charged.

Number requests together starting at one. Let i₁<…<i_k be the ordinals of D's errors and put p=i_k, or p=0 if k=0. Fix a≥2 at least the largest number of alternatives to any one predicted symbol. Use

    S = b_P + 1 + 2⌊log₂(k+1)⌋ + ⌈log₂ binom(p,k)⌉ + ⌈k log₂ a⌉,

where b_P is a fixed bit width for the starting control. All logs are binary. With the blank predictor, only exposed nonblank values and tagged walls can be exceptions. No trailing blanks cost anything.

## Code, time and application

Send the control, the binary numeral for k+1 prefixed by its length minus one zeros, then the raw binary numeral for

    a^k ∑_{j=1}^k binom(i_j−1,j) + the k correction digits in base a.

Use the empty suffix for zero. PI-10 supplies the message end. The position rank is strictly below binom(p,k) by Pascal's identity, grouping subsets by largest member. To invert, peel off the digits, then for decreasing j take the largest x≥j−1 with binom(x,j) at most the residual rank and subtract that value. Pascal's identity leaves residual below binom(x,j−1), proving exact inversion. Thus no p field is required. Use integer doubling and binary search. With s actual message bits, k=O(s+1), and searched numbers have O(s+1) bits since binom(x,j)≥x−j+1 for x≥j. Ordinary integer arithmetic by tape sweeps therefore costs poly(s+1).

One fixed PI-10 emitter runs this restart simulation. Transform error ordinals into gaps, consuming a binary countdown only at requests. Low-digit-first decrement with a high marker and return takes linear total time in the gap plus its bit length by summing carry frequencies. No scan of all corrections per step is needed. Buffer and release each complete frame in linear time. Its time through the specified frame is O(t+τ+n+poly(s+1)), including bin(q) startup since log q≤4n. No stopping time is encoded. If S≥log n or t+τ≥n² the claim follows from t≥n. Otherwise poly(s+1)=o(n), and inserting the emitter in PI-10 with s≤S proves the claim. The native reset, verification and two-tape costs are those already charged in PI-10.

**Consequence.** For disjoint intervals the sum of n²/[2^S(1+S)² L²G] is O(total elapsed steps plus total predictor time). When k=0 the nearly quadratic charges add directly. If t+τ≤n^(2−ε), then S≥ε log n−O(log log n). One error therefore requires p=Ω(n^ε/(L⁴G)). If p≤L^d for fixed d then k=Ω(log n/log log n). A version reused in different intervals may be charged separately. Applying the lemma to their contiguous union charges each incoming cell once, but gives only one terminal-frame bound. Neither claim forces a contradiction at arbitrary FP degree.

## Sharp obstruction to deleting all blank positions

For each M place a single marker d cells to the right of a head on an otherwise blank tape, M≤d<2M. Use the same control and q. Other tapes can stay idle. A fixed interval emits the frame for d repetitions of positive unit x₁ and answer 1. Mark the initial blank locally, emit thirty ones per blank on the outward scan, then two ones and zero. Rewind to the new start mark. Two further passes emit fifteen ones per position and zero, then one 15-bit unit per position and the answer. The frame length is 60d+5 and time is Θ(d). One incoming marker is enough. The first scan must distinguish each tested blank from that marker. The start can lie away from all walls. Such intervals may follow separate preparatory writes or occur in one loop with the loop counter on an idle tape.

Even an alternative emitter allowed O(M) time per message can cover only O(1) of these M distinct frames per message. At fixed q, some frame requires at least log M−O(1) message bits. This refutes a constant-bit charge per nonblank irrespective of position. The examples are valid pairs, with no claim of failure on PI-10.

**Checks.** Run `python3 -B atg/results/E/cycle12.py` with Python 3.10+ and assertions. Output on Python 3.12.3 was `59049 128 4621 3016 256`, counting ternary words, synthetic two-tape traces, unique within-trace requests, corrections, and marker-frame checks. Review the symbolic stopping condition, raw numeral end, and frame alignment. The next test is a predictor with paid initialization that controls corrections on actual selected frames despite repeated use of a common stored string.
