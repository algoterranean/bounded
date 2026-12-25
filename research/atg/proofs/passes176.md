# PI-158 · Use the early physical scan to pay for every candidate

Cycle 176, PI for X review. Original marked [v1](../results/Z/cycle32.md), inclusive square and any satisfying output. This connects [R129](../results/R/cycle129.md) with [PI-157](debt175.md) and [R171](../results/R/cycle171.md). It removes the simultaneous-offer hypothesis from the active test. It does not remove the cost on successful inputs.

## Conditional theorem

Assume PB. Fix e and positive unary k,M,J,W, any polynomial observation on the physical history of the scout, and L≥0 unary. Write

    r=k+J,  d₀=45+9 ceil(log₂ k),  Δ=6(r+2),  D=d₀+Δ.
    H≥4D unary,  N=2Dk+2D+H,  cutoff=max(N,L).
    A(n)=2r(n+1)+n+2,  B₀=2D(k−1).

Use one list, cap order and polynomial horizon as in [PI-156](residue171.md), enlarged before the queries. Retain its batch, more than M distinct names, and [PI-157](debt175.md) retreat outcomes. If those three are absent, its last two alternatives remain available. **Additionally**, regardless of which holds, there is one long listed F and J distinct old e successes G through b with the same chosen observation and same pre-wall emitted prefix on c as F. One of the following holds for the family.

1. The physical wall arrives late, T_G+A(n_G)>Q(n_G). The pairs (n_G,T_G) are distinct and different from F's. Even e's own wall on these successful words must arrive after Q(n_G)−A(n_G)−B₀.
2. All these e successes have final slack <2r(n_G+1)+B₀. Each G has a private name above M, separated by more than W from every name of F and every other selected G. No original listed candidate row works compatibly on these successes.
3. The same slack bound holds. They have exactly F's support. Their actual outputs, indexed by discovery, verify their own words and fail all later ones. The satisfaction matrix thus has rank J over every field. No original listed candidate row works compatibly there either.

Here c is the protected scout, T counts actions before the physical right scan, and the periodic candidates are fixed below. The F in this conclusion may differ from any singled out by PI-156. A common-horizon failure of the disjunction or a lost successful fallback outside the stated costs refutes the claim.

## The reserve

Take the token-aligned cut j=n−D on any listed long input. [R163a](../results/R/cycle163.md) gives t<Q(n−3−Δ) at its first raw cell j+1, or the batch. In the PI-157 proof test the actual bound t+D+B₀ for this very target. A protected c reaches the physical wall before Q(n−3−Δ)+n. Since n≥2(3+Δ),

    Q(n)−Q(n−3−Δ)=(3+Δ)(2n+1−Δ) ≥ (3+Δ)n,
    n+A(n) ≤ (3+Δ)n.

This leaves A(n) further updates. The choice of D is polynomial because [Z170c](../results/Z/cycle170.md) stores a trie of right suffixes. A scan tree exponential in D would invalidate this argument.

## The actual active compiler

Use one prime separating all names of long B and 1 through M. Fix one periodic row per long B witness as in [A167b](../results/A/cycle167.md). On B their pre-wall emissions are compatible and use only initial names present on that entry, or an opposing unit produces k errors. Key the first physical wall by (support,n,T,emitted string,observation), identifying listed keys by **independent** trial primes as in [PI-155](fork170.md) and the exact trie of listed emissions. This trigger has no verifier premise. On a match use r rows, initially all long B candidates and then up to J learned rows for that key. Pad with repetitions. A missing key just runs c. If no long entries remain, patch the short ones for a contradiction under no batch.

At the first wall freeze both work scans and save the state of c. For each slot spend 2(n+1) actions going to the left wall and back, parsing in the forward direction to check that row by periodic indexing, including the compatibility and length tests. Work cells are rewritten identically with stationary heads. Remember the first valid index, if any. Make every trip. On return either start R171b on this very wall scan or, if none passed, resume c with its original pending wall action and no other delay. This includes possible halt and emission on that action. On every listed long word the paid time and its own row suffice. Patch the short entries outside the whole table as in PI-155.

A PB reply through b is now an actual lost e success or gives the batch by PI-118 or the scout guard. If T_G+A(n_G)>Q(n_G), it belongs to type 1. The physical scout never trails the logical input except during repayment, when the logical input waits and remains weakly behind. Hence T_G≤t_G+B₀ for e's first right time t_G. If e halted before its wall, an extension batch occurs. Otherwise for any loss with T_G+A(n_G)≤Q(n_G) the controller must have resumed c after all candidates failed. This proves the final-slack bound.

## Learn only on the same support

A failed fallback with different support contains a name outside the key support S. A proper subset could not have the same residue set by injectivity on S. Such a foreign name is farther than W from S and above M by the trial prime exclusions. Mark it. On a same-support loss, install the genuine e answer on S as one more periodic row. It agrees with the exact prefix because c preserves the actual outputs of e successes. Later fallback losses at this key with the same support cannot satisfy this earlier answer. Its restriction to S is identical to the actual answer, and values on the other positions are irrelevant to satisfaction. The learned period and evaluation of each original listed row stay fixed across trial primes.

Use h and R from PI-155 and 3k(2R+1)(J+1) distinct eligible trial primes. Stop on J learned rows at one key, yielding type 3. Otherwise one type and key occurs ≥(2R+1)(J+1) times, necessarily type 1 or 2. In type 1 one changed pair can occur at most h times by divisibility. In type 2 use the induced-subgraph thinning proof of PI-155. In each case select J different successes. Repeated inputs across different trials were allowed until this selection.

All trials and learned entries have fixed polynomial size in the initial data plus bitlength(b+2), including the product with c, 36 rows, marked width and halts. The supplementary preprocessing and checks cost polynomial time in b. PB calls always use the original cap, even though key choices can depend on earlier replies. Only J rows per key enter any table. The preprocessing uses no exponential search for a controller. Existence under PB and guarded generation with an FP selector follow. No internal proof of the entire conjunction is asserted. On type 3, J different correct answers with the same support require at least ceil(log₂ J) names. This bound alone cannot force k errors. The retained learning data do not consume multiple native deadlines on any one input.

See [X176](../results/X/cycle176.md) and [controls](../experiments/frontier163.py). The open step is to use the simultaneous constraints on the actual table, including the possible late wall and foreign names, to obtain genuine misses.
