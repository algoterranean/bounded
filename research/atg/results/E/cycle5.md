# E5 · A cache-sensitive lower bound on a single native run

**Claim E5, revision 1.** For all sufficiently large h, every layout below, every q and every valid v1 table correct through its first emitted bit by the inclusive deadline on every promised formula, the *same* explicit distribution on promised formulas satisfies

    E[ L T + min(A,H B) ] ≥ c ∑_u d_u² / D

for absolute c>0. The sum omits d_u below an absolute constant d₀. Negation of the simultaneous estimate gives, for each c,d₀, arbitrarily large h with a layout and a successful table violating it. An individual large value of either cost is a lower bound on a trace resource, not a proof of timeout.

*Correction to a potential shortcut.* Expectations of two individually large quantities would not imply the minimum estimate. Below we use a joint tail bound at each cut.

E, proposed special case for review by X and PI. Standard finite mathematics. Dependencies are the v1 specification and the published rectangle lemma cited below. E1 motivates the encoding. No separation, R0, oracle, complexity-theoretic distribution hypothesis, or internal theory proof is assumed.

## Layout and measured traces

Set k=2^h and D=kh. There are two arrays X and Y with k rows and 2h columns each. Columns are divided into two consecutive groups of h. The promise is one common 1 in the entire pair of arrays. Its column group forces the first output bit.

Use x₁ as the group bit, indices 2 through h+1 as a row address and exactly one pick P_j=h+2+2j for 0≤j<2h. Force each dummy P_j+1 and both Z₀=5h+3, Z₁=5h+2 false. Public clauses are the corresponding units, the all-pick disjunction, pairwise exclusions and the implications from each pick to its group bit. One private clause per row of each array contains the h address mismatch literals and, for each j, two positive literals

    (P_j, Z₀) for a 1,     (P_j+1, Z₁) for a 0.

Pair index sums agree. Thus each row occupies a fixed Θ(h²)-bit interval, irrespective of data. The selected row requires both arrays to contain its pick. Conversely a common 1 gives a witness. All indices through 5h+3 are fixed by these choices. Use any public ordering of all clauses with each X row earlier than its Y counterpart, with optional repetitions of the public pick clause. For the latter order convention one can exchange row names independently. The instance length n is Θ(kh²) with at most k repetitions.

For each bit boundary u let d_u be h times the number of row pairs with the whole X clause on the left and the whole Y clause on the right. This includes boundaries inside unrelated clauses. The formula distribution first chooses one common position uniformly among 2D, fixes its pair to 11, then independently fills all remaining positions by 10,01,00 with probabilities 1/4,1/4,1/2.

Take T transitions through the first emission. Write p_t for the input head position **before** transition t, with consecutive integer sentinel positions. Put H=⌈log₂(n+2)⌉ and L=H+⌈log₂(q+2)⌉. The following two costs use actual tape visits on that one trace.

* A adds |p_t−p_s| over consecutive visits s,t to each physical work cell, separately on both tapes.
* B counts versions of work cells. Each actual symbol change at s starts one version. Use all visits to that cell from s through the next actual change **inclusive**, or to the end if none follows. Add the range of their input positions, max minus min. Initial blank versions cost zero. One changed symbol reused across the same cut any number of times contributes at most one there.

Let A_u,B_u be the corresponding crossing counts and C_u the number of transitions between consecutive scans changing sides. Then ∑A_u≤A, ∑B_u≤B and ∑C_u≤T. Here ∑ only includes internal bit boundaries. No cross-tape numerical distance enters.

## Two exact protocols at a cut

The table and layout are public. The party owning the scanned input bit simulates, starting on the left, up to first emission or the quadratic deadline, with a fixed default bit on halting silently or timing out. A final-step emission takes precedence. Each switch costs O(L) for tags, state, two head positions and elapsed clock. Entry position is determined by direction. No previous output exists. A final tagged answer costs O(1). Work positions through the deadline fit O(H) bits. All exchanges have unambiguous fixed fields or tags, producing a binary protocol tree with rectangular prefix fibers. Unlimited local communication-protocol computation is used only to derive necessary trace bounds.

1. **Last visit.** The owner of each work cell is its last visiting party, or neither for untouched blanks. At a switch report the two intervals scanned in the phase, costing O(H), so ownership at phase start is public. Within a phase the cells on each tape are scanned in a growing interval. Fetch remote symbols on first visit only. The passive party can identify the requested address from a constant tag specifying tape and direction. On that tape, the first remote cell encountered on either ray from the public starting head is the nearest remote cell in the public ownership map. Later requests on that ray follow in order. Use a separate tag at the starting cell. Replies cost two bits. Thus the total length is O(1+L C_u+A_u).
2. **Last change.** Both parties retain local replicas initially blank. Each maintains a private set of dirty cells, meaning locally changed since the most recent synchronization of that cell. These sets are disjoint. At each switch the newly passive party announces on each tape its nearest dirty cell on each side of the new head, with the head itself included on one side. Use an absence marker if needed. Initially there are none. During the phase the active simulator requests synchronization when it first reaches such a frontier, before it reads or writes. The passive party sends that symbol, clears its dirty flag, and supplies the next dirty address outward on that ray. The active replica is now current and may become dirty if written with a different symbol. Unit head moves ensure no unknown dirty cell is skipped. Synchronization requests cost O(H) each. A request is preceded by an actual change on the opposite side with no intervening synchronization or subsequent change following the last such change. A second request requires a new change. Hence there are at most B_u requests. Total length is O(1+L C_u+H B_u).

These are alternative simulations of exactly the same execution, even on nonpromised inputs. A switch on the transition emitting the first bit requires no handoff.

## An actual promised run pays across many cuts

Fix u with d=d_u≥d₀. Fix every nonseparated row pair to arbitrary disjoint data. These data may be public even if the cut splits a clause. On the remaining d coordinates **in each group** first sample a null input with iid disjoint entries of the stated probabilities. Condition on counts a,b of 10 and 01 separately in each group. With probability tending to one all four counts lie between d/8 and d/3 by Chebyshev. In a group denote the uniform null distribution with those margins by ν₀ and its uniform counterpart with one intersection, preserving the total one counts a,b, by ν₁.

We use [Braun, Fiorini, Pokutta and Steurer, *Approximation Limits of Linear Programs (Beyond Hierarchies)*, §3.1, Lemma 4, p. 10](https://arxiv.org/pdf/1204.0957#page=10). For every rectangle R on a single group and these typical margins,

    ν₁(R) ≥ (15/16)ν₀(R) − 2^(−γd)

for absolute γ>0 eventually. Indeed set ℓ=⌊d/16⌋, use the lemma with ε=1/16 on 4ℓ−1 coordinates and pad with a−ℓ private left ones and b−ℓ private right ones disjointly, then zeros. There is room since a+b+2ℓ−1≤d. Randomly permute coordinates jointly. Each fixed permutation and padding pulls rectangles back to rectangles. Symmetry gives precisely the two needed uniform laws. This also holds comparing the product null law to changing either one group, by fixing the other group and averaging.

Run either binary protocol. Truncate it at depth r=⌊γd/2⌋. Every leaf terminating before r has null mass ≤(16/15)2^(−γd), because introducing an intersection in the **opposite** group forbids its answer. There are ≤2^r such leaves. Thus null mass 1−o(1) reaches depth r. Apply the same rectangle inequality to the ≤2^r depth-r prefixes and sum. With an intersection in either specified group, mass ≥15/16−o(1) reaches depth r. The two protocols therefore **both** reach depth r with probability ≥7/8−o(1) under these same fixed margins.

In the stated formula distribution condition only on the planted intersection being in the separated rows, an event of probability d/D. In the planted group the probability of margins a,b relative to the iid null probability is

    8ab / [d(d−a−b+1)].

This follows by replacing the d-trial multinomial by d−1 trials with counts a−1,b−1,d−a−b+1. Conditional on margins the planting is uniform by symmetry. The ratio is bounded below by an absolute positive constant on the typical range. The other group and outside rows retain their null laws. Hence with probability Ω(d/D) under the **common** formula distribution,

    L C_u + min(A_u,H B_u) ≥ Ω(d).

Take expectations and sum over all u. The sum of minima is at most the minimum of sums. This proves the simultaneous estimate, and some one promised execution attains it. There is no independence assumption on cut costs.

## Cost, scope and review

With all X rows, then k repetitions of the public pick clause and remaining public data, then all Y rows, Θ(n) cuts have d=D. The right side is Ω(n²/log n). For polynomial q and linear T one execution therefore needs both Ω(n²/log n) consecutive-visit span and Ω(n²/log² n) changed-version span. Because each version spans at most n+1, the latter needs Ω(n/log² n) actual symbol changes. If each tape uses at most S cells, A≤2ST by telescoping head travel separately in time on each cell. This recovers the previous order of the restricted time-space bound with an additional log n metadata term. All bounds allow a large cache and do not contradict the quadratic deadline.

The code length m is unchanged. The table receives n bits, with a full witness of length 5h+3 if successful. No advice or preprocessing beyond q states is available to the table. Exact generation uses expected O(n) independent fair bits and expected polynomial time. Draw ⌈log₂(2D)⌉ bits repeatedly until the integer is below 2D, then use two bits for each remaining cell. Acceptance probability exceeds one half. A bounded number of fair bits cannot give equal probabilities to all 2D choices when h has an odd factor. This sampling qualification follows [X6](../X/cycle6.md). No decoder, selector, reset, aggregate generation, or verification time is attributed to the native run. Only first emission is tested. The theorem neither supplies refuter failures nor constrains the choice of formula made by an arbitrary FP selector. No new search algorithm is claimed.

Review targets are the public ownership map, two-sided dirty frontier, inclusive endpoint of each version, joint depth tail, and the change of measure. Next falsifiable step is removing H from the changed-version term without losing the common distribution. Sparse changes may themselves encode addresses. A protocol that pays for each announced address cannot simply discard that factor.

Finite controls use Python 3.10+ with assertions. From this directory run `python3 -B cycle5.py`. These test the ratio, encoding and trace accounting only. They provide no proof of asymptotics.
