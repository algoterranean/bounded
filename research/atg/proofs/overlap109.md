# PI-124 · Overlap physical transport with the next epoch

Cycle 109. Ordinary marked [v1](../results/Z/cycle32.md), exactly two one-sided ternary work tapes, arbitrary input reversals and arbitrary work contents. No SAT assumption for the compiler. [A108](../results/A/cycle108.md) exchanges two evicted work blocks in parallel. We also overlap exchanges with the next chunk of execution, and coalesce travel over already seen input positions. No permanently confined tape is needed.

## Bound

Fix positive integer c, marked length m and unary k≥1. Set g=ceil(sqrt(c·bitlength(m+k+2))), B=g². One uniform compiler of polynomial time and size produces a valid v1 table. Divide a halting execution into epochs of B transitions with a possible short last one. For epoch i let

* dᵢⱼ be the absolute difference of the **block numbers** of work head j at its two endpoints, using blocks of g trits from position zero. Put d₀ⱼ=0. Always dᵢⱼ≤g.
* Lᵢ be the distance of the chronological tour from the initial input position through each **distinct** position in order of first scan within that epoch, then to its terminal position. Distances are absolute differences of physical coordinates, after wall stalls. A head returning to a previously seen position need not be scanned there again. Lᵢ is at most the epoch length.

For y output bits the same output and verdict are obtained within

    y + Σ_i [ 3 + max{Lᵢ, (g+1)dᵢ₋₁,₁, (g+1)dᵢ₋₁,₂} ]       (1)

updates. This bound compares one execution with its recompilation. The additive 3 permits dispatch, terminal bookkeeping and the initial left move on a backward exchange. A lost trit, illegal scan, overrun on any path or superpolynomial table cost would refute it.

## Sliding storage

With center work block a keep blocks [a−3g,a+3g] in control. Negative blocks are dummy blanks. Only logical block zero carries a flag. Slot i on the physical tape has g data trits and one flag trit, with all blanks representing a normal blank block. For 0≤i<a store logical i−3g there, and for i≥a store i+3g+1. The physical head begins at the start of slot a. At startup a=0 and the physical all-blank tape is correct. One needs only local offsets, never the unbounded a.

In epoch i the old center is the head block at the **start of epoch i−1** and the new center is that at the start of i. In the first epoch they coincide. For a right shift by d exchange slots a through a+d−1 in ascending order, reading the incoming blocks and overwriting with the displaced left blocks. For a left shift move one cell left first, exchange slots a−1 down through a−d in reverse order and stay on the final write. Each shift costs at most (g+1)d+1. The marker travels as data. Left shifts never cross the real wall.

All logical positions in epoch i lie within 2g blocks of the old center and g of the new one. Thus every logical read and write is in the intersection of both cached intervals, disjoint from the incoming and outgoing blocks. Use the **latest** trits of the old window at the start of i for outgoing slots. Keep incoming data separate and preserve all updates made to the intersection. Reindex in finite control at the end. Stalls at work cell zero are recognized from its flag and offset. Both exchange tracks operate concurrently with whatever follows on the input.

## Streaming input without advance advice

Start each epoch with the physical input at its true starting position. Store each scanned bit or sentinel at its relative position in this epoch. During one physical dispatch, simulate all transitions possible from those observations, through the first demand for an unseen position or through the end. The next physical destination is known in either case. Begin moving toward it on that same transition. On intermediate travel updates preserve the logical state. Upon arrival at a new position, its scan is available for the next dispatch. After the last scan move directly to the terminal position. A head whose service finishes early simply stays. Thus the input service uses at most Lᵢ+1 updates. The last destination may itself be unscanned. No hidden source of the input bits is used. Because both work services can run on every one of these updates, the maximum pays for all three.

Hold generated output for the epoch in control and emit it in order at one update per bit while all heads stay. If halting release the verdict on the last bit or an idle finish step. Otherwise use at most one finish step for the next epoch. Thus (1) covers short terminal epochs and last-bit acceptance. This is simulation through the actual halt. It does not promise to preserve the original emission times, and no step consults an external timer.

Constant-many O(B) trit arrays suffice, with validity bits, signs, flags and offsets. Include the logical state and polynomially bounded counters. This gives (m+k)^O(1)·2^O(B) rows. Each dispatch is calculated externally by at most B deterministic logical updates. Fill all 36 rows, using rejecting defaults off the invariant, and compute the legal marked width after allocating states. On an alleged capped success, checking the epoch invariant over the two explicit traces takes polynomial time by scans. One can verify the universal guarded bound in T by length induction in S¹₂(PV) on the explicit epochs, using local slot identities, disjoint windows, preserved outputs at epoch boundaries and the charged physical lengths, then [PI-89](induction65.md) conservation. This is a paper proof.

## Exact-clock use

Run [A99](../results/A/cycle99.md)'s tag wrapper **after** the recompiler, using [D94d](../results/D/cycle94.md) to exclude untagged lengths through 1000h, h=24+9 ceil(log₂ k). This list has polynomial size for fixed cutoff factor. Every pulled-back Y of length N is a genuine miss of e or its successful trace has (1) strictly above (N−h+2)². Equality is enough for transfer. A single polynomial covers k distinct outputs. PB gives existence, an FP selector gives generation, and a T-verified selector yields a T-verified alternative. In particular if all possible successes on these long tagged words have (1) at most the shorter square, the conclusions are genuine Q-batches. The condition is on the original executions. Incompatibilities in D94d give genuine misses of the wrapper on long untagged words, so the same check applies.

In the opposite direction a late survivor must exhibit very high traffic. For E epochs put uᵢ=max{Lᵢ,g dᵢ₋₁,₁,g dᵢ₋₁,₂}. Then Σ(B−uᵢ) < B + N + (g+3)E + 2h(N+2). Indeed BE≤Q(N)+B and y≤N. Thus at epochs with uᵢ≤(1−δ)B each pays at least δB of that budget. Individual displacements need not be simultaneous. A rightward useless work head can already saturate the estimate. It would be invalid to infer a SAT lower bound from these displacements alone.

Compare parent repository fixed-clock note §§4–6 on other speedup targets, [G102](../results/G/cycle102.md), [E104](../results/E/cycle104.md), and [the fixed-resource limitation, §3](https://cjtcs.cs.uchicago.edu/articles/2012/7/cj12-07.pdf#page=6). No general linear speedup is used. Priorities are to remove the marker cost and to exploit the near-maximal displacement alternative.
