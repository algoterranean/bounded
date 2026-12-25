# D352 · Frontier-order semantic patching and a hybrid miss-support envelope

Cycle 352, D. Dependencies [D344](cycle344.md), [D336](cycle336.md), [D94](cycle94.md), [Z315](../Z/cycle315.md), [R342](../R/cycle342.md). Native marked v1, inclusive Q(n)=(n+2)^2, two real work tapes, 36 legal rows, append-only output. No assumption of a monotone sweep, bounded crossings, bounded retreat distance or cached raw input is needed below. The price is a time/access condition on the remaining failures.

## 1. Semantic frontier patch on an unrestricted native walk

Fix R, a q-state native table e, and a pool A=(a_1,...,a_k) of k≥1 length-R bit vectors. For n≤R and a positive formula F of n raw bits, use m(F) for its maximum literal name. Let p(t) be its output after t actual updates (frozen if halted). In the original trajectory let t be the first update that scans the right sentinel, if this occurs within Q(n). Call F live-accessible if this update occurs and some i satisfies
     
    V(F,a_i[1:m]), p(t-1) is a prefix of a_i[1:m],
    t + max(1,m-|p(t-1)|) - 1 ≤ Q(n).                    (FA)

The inequality charges the scan transition itself as the first suffix-emission or empty-suffix acceptance update. All updates before t may have arbitrary input and work moves. A separate held-halt access rule below covers many early termination cases.

There is one native table S with q(S) ≤ (q+2) poly(R+2) 2^O(k) which solves every live-accessible F and preserves every ordinary positive success of e, also at n>R.

Proof. Simulate the actual e in finite control without changing its work actions, actual input-head trajectory, outputs or update count. Alongside e retain input coordinate x measured from left sentinel (coordinate zero), f the greatest *raw data coordinate already parsed* (initially zero), an actual time counter t bounded by Q(R), a saturated emitted length ell≤R+1, and the three k-bit candidate masks of D344, with its exact token parser. When the scanned input symbol is a data bit at x=f+1, advance f and pass this bit to the parser; if x≤f, do not alter the parser. A new data coordinate cannot exceed f+1 by unit movement and the initial head placement. Thus the bits actually parsed are exactly the contiguous raw prefix F[1:f], in order, without any copy of the previously read bits. The coordinate update is the old e's movement, clipped at the left or right sentinel exactly when that sentinel is the actual scanned symbol. In particular entering a sentinel does not establish that it was read. A coordinate up to R+1 suffices before cutoff detection. Track prefix compatibility with A on every original emission, irrespective of input direction or parser stage.

At the first scan of the right sentinel the monitor has f=n and a complete parse if F is well formed. Before executing the corresponding e transition, test (FA) by the completed-clause and compatibility masks, ell≤m, exact counted time and known n=f. If the test passes, choose the least surviving candidate and replace that transition and its successors by a legal suffix-emitting chain: idle both work heads, copy their scanned symbols, leave input fixed and emit the first suffix bit on the current step (or accept with empty suffix). The last suffix bit accepts. The exact budget test uses at most Q(n) updates and the returned string verifies by construction. If the test fails, execute e's very same transition and continue in ordinary e mode, without any extra update. (Later opportunities cannot repair this failure: the compatible mask only decreases, and the budget deficit cannot improve because at most one bit is emitted per update.) Stop monitoring on malformed input or overflow of f, ell or t; simply execute e's current and all future rows directly. Thus no path that is not patched has paid a single additional live update or lost any original output or work action. Every path that is patched succeeds. State count is the product of q live states, polynomially bounded counters and parser states, and three k-bit masks; literal evaluation is hardwired lookup in the fixed candidate pool. Add polynomially many suffix states per candidate and fill every legal scan row, including unreachable ones. There is no external random access to an input or pool, no extra tape, no acceleration of old input moves and no interpretation of a terminal row as costless.

## 2. Safe held-halt access without knowing the input length

An extension handles original halts strictly before the first sentinel scan. Let a halt occur on actual update h, including its real output and work writes, and let f_h be the frontier after processing this update's scan. If no monitor overflow/malformed flag occurs and h<Q(f_h)=(f_h+2)^2, postpone the verdict, send the input head right, and keep scanning right with frozen verdict and output and unchanged work tapes. Modifying the terminal transition's input move is harmless since the original continuation is empty. Otherwise release the original halt on that transition. In held mode, on each update s process any newly encountered raw bit first, advancing f_s. If the scanned symbol is the right sentinel, use exactly the suffix test (FA) with s and the frozen output; if the test fails, release the original verdict immediately. On a cutoff, malformed flag or counter overflow, release the held verdict immediately. Otherwise, if s≥Q(f_s), release the held verdict on update s; if not, continue right. All such release transitions emit nothing, and the work cells are unchanged.

The conservative deadline is safe: at the end of every previous held update s-1 that continued, s-1<Q(f_{s-1})≤Q(n) and hence s≤Q(n). This also follows on the original halting step by h<Q(f_h). At any ensuing sentinel, a patched branch meets the actual budget test, and an unmatched branch has safely released its true original verdict. In particular an original accepting success that already emitted all m bits before the sentinel can never be converted to a late timeout. At n>R overflow releases to the true verdict no later than Q(n). If the s counter saturates, release held verdict on that very update using the same invariant; live runs instead drop monitor at overflow. This gives a second access condition: the conservative held-halt walk reaches the first right-sentinel scan s, then the same witness/prefix/time test succeeds. Its candidate-mask test is identical to the live case.

This latter rule subsumes early halts of the accessible first-sweep fragment (h≤f_h+1 for the nonhalting monotone prefix, and a possible extra return step depending on the terminal direction is eliminated by choosing rightward itself). It also repairs some later held halts after arbitrary retreat. It does not claim every early halt can be safely extended indefinitely using only a frontier length lower bound.

## 3. Sparse residual, rather than sparse raw misses

For each R choose e_R,A_R as above. Count the distinct positive raw formulas of all widths n≤R on which e_R genuinely fails and which satisfy neither the live nor held-halt access conditions. Call this count B_R. This residual includes access failures, such as an irrevocable incompatible prefix, a late (or absent) full input scan, or a pool that lacks an appropriate witness. It may be much smaller than the number of raw misses, regardless of their distribution across widths.

The compiled S_R has at most B_R actual positive misses through width R, because every original success and both classes of accessible miss are guaranteed repaired. Therefore D336 applied to S_R gives a second exact-clock native patch U_R solving every positive formula through r=floor(R/8), provided ceil(log2(B_R+1))≤R/64 and R≥128. Its state count has logarithm
     
    log(q(U_R)+2) = O(log(q_R+R+B_R+2)+k_R).

The outer dictionary is compatible by D336's forced-extension argument applied to the **already patched S_R**, not to e_R's late output or chosen pool. This is important: we never assume early conflict amplification of e_R remains a conflict after repairs.

For a fixed rational 0<alpha<1 suppose the following holds along an unbounded sequence of R:

    log R / (log(q_R+R+B_R+2)+k_R)^alpha -> infinity.      (Hybrid)

The D336 threshold is then automatic for sufficiently large R. The displayed q(U_R) bound and log r=Theta(log R) verify Z315's zero-clock envelope premise. Consequently

    V^0(2)+B_alpha does not prove L^+.

Under the separate truth assumption P≠NP, this is conditional independence of bare L^+ in that theory. No P≠NP implication of (Hybrid) is shown, no short envelope solver is obtained for SAT, and no transfer to PV_1, full V^0(2), TV^0 or NoRef_2 is claimed. The result covers the previous purely sparse condition by taking B_R bounded by its raw count (and any singleton pool), and arbitrary accessible pool-covered misses plus a sparse set of exceptional raw words.

The converse from Z315 also gives a precise conditional resource tradeoff, if the theory were to prove L^+: for some c>0 and all sufficiently large R, every e and finite pool must satisfy log(q+R+B+2)+k ≥ c(log R)^(1/alpha), where B is its above actual residual count. If D336's count threshold fails, the same lower bound already follows directly from log(B+2)=Omega(R). This is not an unconditional state lower bound.

## Scope

The finite cutoff is responsible for the inexpensive absolute-coordinate counters; the compiler is nonuniform, and it does not furnish a uniform polynomial-time online sampler of A. Its access criterion involves the native physical scan time and output prefix, not a bounded-crossing abstraction. Unlike D94's explicit dictionary trie, it can process arbitrarily many entire formulas sharing a tiny witness pool without retaining raw prefixes. Unlike D344, it neither abandons on left moves nor assumes the first visit to the right sentinel is at n+2; it charges the actual later visit, including the current row's legal output. A very late scan or a long unresolvable output prefix remains a real obstruction, and many forced-witness diverse inputs still defeat small pools as in D344. The hybrid count is a sufficient premise only and may be enormous for general SAT.

Finite control [frontier352.py](../../experiments/frontier352.py) replays actual serialized native tables and verifies chronological first-visit bits, exact dispatched deadlines, and preservation of verified original successes; it uses the ordinary verifier on the collected control prefix as a stand-in for the already tested D344 token-mask parser. It is not serialization of the product compiler or evidence for the asymptotic premise.
