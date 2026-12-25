# PI-105 · Uniform, randomized and nonuniform full-clock tests

PI, Cycle 80. Use T, U, D and K of [PI-103](density79.md), and the binary exponent, M and b_j of [PI-104](windows80.md). A printer receives e,k. It must print a marked good pair missed at the true deadline. Its time includes preparation, access and output. Advice is one string of polynomial length in b_j indexed **only by the number b_j**.

The following conditions are equivalent row by row. Each resource statement allows some fixed standard j≥1 and a polynomial bound in b_j. No supplied exponential buffer is needed as input to an actual standard printer.

| Positive theorem | Standard requirement |
|---|---|
| U proves L* | A deterministic printer |
| T+D proves L* | A randomized printer with worst-case time bound and success ≥2/3 on every input |
| T+K proves L* | A printer with advice, equivalently a missed pair of length ≤b_j for every e,k |

The last row also characterizes proof over T with all true universal closures of bounded PV formulas. Adding U to T changes neither of the last two rows. None of these proof premises is asserted. A mismatch in one row refutes the comparison.

## From proofs

By PI-104 take a standard window H_i. Generate its exact activating buffer b_(i+1) in ordinary deterministic time polynomial in that length by power scans and writing. For U use open witnessing. For D apply the forward part of L78c to H_i, including the buffer in its input and cut size. The forward compactness argument only needs a universal theory and an open search predicate. It requires no perfect table. Now PI-103's random correction loop prints a miss. A fixed increase in j absorbs any polynomial overhead. Standard truth gives the pair bound directly for K or true bounded closures.

## From uniform and randomized printers

For a polynomial time bound in b_i choose j>i such that b_j dominates the bounds for every e,k. On H_j inputs use the supplied length to run a clocked version of the printer with enough steps on the active guard. Set a default otherwise. An ordinary deterministic solution gives a true universal assertion in U. In the randomized case verification is polynomial in the total input length. Amplify on each input length to one common seed good for all inputs of that length except with probability below 1/2 over the seed. A single D assertion gives existence of such a seed. Use input tupling with a provably correct projection and invalid defaults. This proves H_j, hence L*.

## From the pair bound to advice

Fix m=|e| and k. Use rows consisting of all valid programs of this marked length. Invalid codes have the fixed failure. Take B=b_i for the pair bound. Form X_e expressing existence of a verified miss through B. Use an explicit field for y including length tags. Simulation and verification take a polynomial in b_(i+1), so by the v1 compiler all X_e have length at most N=(b_(i+1))^c for a fixed c. Every X_e is positive. Any solution projects to a genuine missed pair.

Take columns all positive words of length at most N. Put a one at (e,F) exactly when e succeeds through (|F|+2)^k. The finite [PI-81 cover argument](ascent57.md) gives either

* ≤N+2 rows covering every column by ones, or
* ≤m+1 witnessed columns hitting every row by a zero.

While some row covers at least half the remaining columns, choose it and delete those columns. Starting with fewer than 2^(N+1) columns, this finishes within N+2 choices or leaves a nonempty remainder on which each row misses more than half. In the latter case m+1 independent draws from that remainder hit all ≤2^m rows with positive probability. Include arbitrary satisfying assignments in advice.

In the first case simulate the chosen programs on X_e and project the first success. In the second simulate e on the witnessed list and output the first miss. Empty row sets require no advice. Simulation lengths including (N+2)^k and all costs of reading the advice, simulation and projection are polynomial in b_(i+2) with fixed degree independent of m,k. This extra clock cost need not be polynomial in N.

Choose a fixed j≥i+2. At a common value B'=b_j store all advice for every (m,k) giving this same B'. There are at most (B'+1)² pairs since both entries are ≤B'. A tagged rectangular table and sequential lookup cost polynomial in B'. No efficient preparation claim is needed. Conversely a printer's output length is bounded by some b_j.

## Internal use of advice

For an advice printer with bound b_i^c, take a larger H_j as in the randomized case. At each total input length s store advice for all indices b_i≤s using a polynomial rectangle with tagged lengths. Every active input of length s can recover its own index by capped scans. Assert that one such rectangle makes the procedure succeed on every guarded input of that length. This true unary K axiom proves H_j directly. Alternatively all true universal closures of bounded formulas include H_j with the output bound and default made explicit. This completes the comparison.

The constant-k analogue is PI-81. The proof here controls the extra powers of k and the possible collisions of length indices. It does not make a nonuniform printer uniform. See [A79](../results/A/cycle79.md) for finer criteria at fixed L₂.
