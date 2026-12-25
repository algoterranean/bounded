# PI-10 · A v1 lower bound on regenerating selected failures

PI, with X. This is a port-free result on actual replies. It neither requires P ≠ NP nor assumes the recovery construction R0. [Menu and routing lemmas](menus.md), [audit](../results/X/cycle9.md). It uses ordinary fixed-machine two-tape simulation. It does not read a native transition table at unit cost.

## Statement

There is a polynomial-time PI-6 procedure, with possibly smaller absolute ρ, at every sufficiently large q, with the same miss or distinct-reply budget alternative. Additionally, for **every fixed** deterministic multitape emitter P there are constants c_P>0 and q_P such that for every q≥q_P, every legal prior menu in the procedure, every verified failure on its current table, and every binary string z the following holds.

Let n be the failure's formula length, L=⌈log₂(n+2)⌉, s=|z|. If P on bin(q),z finishes writing a frame containing that same formula and **any** satisfying assignment for it by step T, then

    2^s (s+1)² (n+T) log₂(n+T+2) ≥ c_P n² / (L ⌈log₂(L+1)⌉).          (1)

Here a frame is 1^d 0 followed by d bits, the ordinary pair encoding. Frames are concatenated, possibly indefinitely. Only complete, correctly parsed frames count, starting at the first stream bit. A malformed pair inside a complete frame may be skipped. The emitter is given neither the table nor the menu nor any previous work for free. Its output is sequential, at most one symbol per step. The negation would require defeating every such procedure, with one fixed emitter per procedure and arbitrarily small ratios along unbounded q. In particular the **first** selected failure has this property, even if no second call is made.

## Construction and uniformity

Start from PI-5 and use PI-7's safe menu dispatch, delaying output until verification. On a miss clear the work tapes and rewind. The prefix trie already handles n≤H=⌊(log₂ q)/4⌋, so log₂ q≤4n on entry. There is no copied recovery table. Reserve a fixed interpreter and a chain of O(log q) states writing bin(q) plus a delimiter. The compiler is uniform and independent of P and the selector. As in PI-7, choose the fixed branching width first so the preliminary cost is at most n²/3+o(n²). Reducing ρ leaves space for the chains, fixed states and padding. Empty or very short inputs are handled entirely by the prefix trie. A malformed formula need not succeed.

Consider first a fixed multitape controller, with a retained copy of F and the binary parameter. Put

    B=⌊n²/(L ⌈log₂(L+1)⌉)⌋.

Enumerate standard two-tape stream machines by positive integer j in shortlex description order. Invalid descriptions are inert. A single fixed multitape interpreter simulates t steps of machine j with cost O((1+j)^a(n+t)) for some absolute a, including tape initialization and erasure when s=O(L). Indeed a description has O(log(j+1)) bits, transitions can be scanned linearly, and each of the two tapes uses fixed-width blocks for that machine's symbols with physical heads at the simulated positions. Track the span ever visited for resetting each tape. Input and output conventions are fixed. The emitter has no surviving configuration between trials.

For j=1,…,⌊log₂ B⌋ and s=0,…,⌊log₂ B⌋ set

    t=⌊B/(2^(j+s) (1+s)²)⌋.

Skip the whole layer if t<n. Otherwise try every z of that length for t steps. Integer budget computation costs polynomial in L over all layers. The finite fuel can be prepared in O(t+poly(L)) steps per layer by a binary countdown, least significant digit first, retaining the high mark. Across t decrements the number of ripple positions visited is O(t+L) by summing the frequencies of carries. Return to the low end after each decrement. Save t unary marks and walk one mark per simulated step, rewinding between trials. No logarithmic arithmetic cost is incurred per simulated step. Copying the input and enumerating the next z costs O(n+L) per used trial.

Parse output as it is emitted. A unary d can be held as d marks and consumed on reading the body. Buffer complete frames and check each in linear time in its size. Compare the inner formula with F, rewinding only as far as scanned, and test equality of the ends. A too-short frame never requires a full scan of F. Verify only a matched formula. In v1 a unary index can be followed out and back on the assignment tape while scanning its named occurrence, marking the largest visited index and checking the exact answer length at the end. This takes linear total time, including the guard on an overlong index. The first valid match permits output and halt. A partial final frame costs no more than the emitted prefix for storage and cleanup. Thus, even for an adversarial stream, all parsing and verification fit the above trial bound.

The total logical cost, apart from O(n+poly(L)), is bounded by a constant times

    B ∑_{j≥1} (1+j)^a 2^(−j) ∑_{s≥0} (s+1)^(−2) = O(B).

Use the Hennie–Stearns simulation of **this one fixed controller** on the two native work tapes. Input can be copied first, including bin(q), with marked origins and a fixed track alphabet. The input head may then stay put. A final answer may be copied from the simulated tape, or streamed at logical emission. The fixed block and initialization costs are absorbed by O((n+B) log(n+B+2))=o(n²). This uses the ordinary fixed tape theorem, with no intermediate oracle requests. In particular the preliminary menu and the entire fallback fit the inclusive deadline for all large q. Both are deterministic. The compiler writes O(m) bits plus the polynomial menu construction. Generating its fixed part does not require evaluating P or R.

## Lower bound

Any fixed P has a fixed two-tape streaming realization j using at most C_P (n+T) log₂(n+T+2) steps through the given frame for s≤log₂ B. Use the usual online step simulation of its work tapes, reporting each output bit at that simulated step. Input length is O(n+s). Completing a matching frame entails T≥n. A halting-time speedup alone would not give this prefix property. The simulation moves at most O(2^i) cells per level-i rebuild and charges each such rebuild to Ω(2^i) intervening steps on that side after initialization, for O(log(T+n+2)) levels. See the simulation discussion and source in [R](../results/R/recovery.md). No interpreter state has to survive an external call.

If this bound fits in an active trial the native program succeeds on F, contradicting failure. Otherwise it exceeds the fuel, or the fuel is below n. In either case multiplying by 2^(j+s)(s+1)² and absorbing rounding proves (1). For fixed j the index range holds eventually because n>H. If s>log₂ B the conclusion is automatic. This proves the assertion with the quantifiers in the stated order.

## What this buys on actual calls

Let R be any fixed FP selector conjectured correct. An emitter with **no message** can run this very compiler and the successive calls to R from q, framing the replies. This involves no recursion at compile time. The emitter prints table descriptions and simulates R externally as needed, without simulating the fallback to generate the descriptions. More generally apply (1) to *any* fixed method regenerating any such list, including one exploiting preprocessing shared among replies. For each prefix ending at reply i of length n_i,

    T_i = Ω_P(n_i² / (L_i² ⌈log₂(L_i+1)⌉)).

For T_i≥n_i² this is immediate. Otherwise use T_i≥n_i and log₂(n_i+T_i+2)=O(L_i). The conclusion holds even if the emitter uses a different satisfying assignment or produces the formulas in another order. It applies as well to a short restart description z, with the displayed loss in (1). The computation that produces a restart state has to be included unless supplied in z.

**Time consequence.** If all frames of the regenerated prefix are complete by m^d steps then each covered n_i is O_P(m^(d/2) log(m+2) √log log(m+4)) for fixed d>0. Indeed n_i≤m^d and the preceding bound applies. Thus a long reply relative to actual regeneration time, even if preceded by shorter replies, is excluded. The degree d here applies to the *whole emitter*, including compilation. It is not automatically the degree of R.

**Unresolved.** These bounds take a maximum over prefixes. They cannot be summed as disjoint intervals. An arbitrarily expensive polynomial regeneration, or many short replies after a single expensive initialization, need not violate them. Nor can an emitter just query the old recovery ports. PI-10 removes that implementation dependency for the stated regeneration bound only. It does not establish NoRef₂.
