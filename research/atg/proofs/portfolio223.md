# PI-169 · Repair choices can come from a ranked search

Cycle 223. PI. Use [E213](../results/E/cycle213.md)'s conditional pullback, [R214](../results/R/cycle214.md) and [PI-168](descent220.md). One concrete implication toward uniform amplification, in contrast with the unresolved contradiction from batches. The conclusion concerns genuine missed words of the **original** e. All intervention costs and the inclusive v1 clock are as in E213. The extra search is external.

## Remove the efficient proposer assumption

Let R be a fixed externally correct FP first refuter. Fix E213's polynomial budgets including the constants on which the compiler and the cutoff depend. For a list B of fewer than k distinct witnessed misses write C(B,z) for its polynomial-time checked joint certificate. Use the original autarky mode, or R214's pre-cut substitution mode with its checks. Take a polynomial bound on the explicit data and their verification in m+k+2 plus the total list length. A shorter mixed mode must still satisfy the single joint controller checks. No assertion that a certificate always exists.

Suppose a polynomial-time designer on the current e,k,B returns the explicit ranked system of PI-168. Its root answers must supply a passing C(B,z) or a k-batch for e. Internal vertices may use other polynomially checked predicates. **No bound on the depth of successful local recursion is required.** A polynomial-time procedure returns one of

1. k distinct witnessed misses of e, or
2. a prefix B of actual extracted misses and a specific replayable defect in the designer's system there.

If the proposed local laws hold on the encountered lists for all the checked transcripts, R gives a uniform FP batch selector. In particular it suffices to give an ordinary polynomial local search on each encountered list whose every local optimum yields a certificate, even if a trajectory takes exponentially many moves. This conditional statement does not assume a uniform algorithm for local search.

**Proof.** Modify the last step of PI-168 to accept either certificate or batch at the root. Its own false-negative conversions continue to target the original e,k, irrespective of B. A defect gives outcome 2. A certificate permits the E213 compiler, whose own early batch finishes as well. Otherwise call R on the actual patched table, perform the arbitrary-length pullback and either finish or append a fresh witnessed miss of e. Restart on the updated list from the original e.

For local search take feasible vertices to be feasible states and rank the complement of the bounded objective value. At a fixed point return its translated certificate. Otherwise query the successor and copy its answer. Use the same C(B,·) check at every vertex. Malformed moves, invalid initial states and failed fixed-point translations are replayable defects. No total exploration or optimality test is used.

Every singleton added has length ≤(m+k+2+bitlength(N+2))^d for one fixed d, N the largest previous length or zero. This uses the E213 bound on the **compiled table**, even if the designer's circuit description is much longer. For U=m+k+2+c with c fixed large enough, bitlength(U^(2d)+2)≤U, and (2U)^d≤U^(2d). Thus U^(2d) bounds every singleton. Auxiliary searches, false-negative batches and defect traces have polynomial cost at this bound. They terminate the algorithm and never feed a larger degree back into the list. There are at most k stages. At k=1 use R. For a fixed proposer without local search this recovers E213b.

**Limits.** A bare existence promise for C can justify a nonuniform choice on a path but does not give the local laws. If a failed certificate query has an unknown valuation, that same valuation would give a batch, but it need not be efficiently available. [A211c](../results/A/cycle211.md) makes this distinction essential. A verified R alone does not verify the controller compiler or all local laws. No argument requires preservation of every success of e or any change to its original alphabet. A fixed R and sound designer for which the procedure fails either verification or its polynomial cost would refute the result. This addresses a selection obstruction only. Without a contradiction from a batch, it has no implication to either independence goal.
