# PI-123 · Common intervals for easy search and hard EF certificates

PI, Cycle 105. Universal T=PV₁, E=T+Dec and the [Z101b](../results/Z/cycle101.md) record for SAT **search** on all raw words at one eligible length n≥72 divisible by three. Its cost is the maximum of explicit Boolean circuit size (including encoding) and EF proof length in bits, with the same conventions throughout. Use Q(n)=(n+2)² and the full marked [v1](../results/Z/cycle32.md) table. [L99a](../results/L/cycle99.md)'s Batch asks for k different missed raw formulas with witnesses for each valid e and positive unary k, without a length cap. Many is its standard common-polynomial bound. PB is the k=1 bound.

## What the proof adds

For either target, L₂ or Batch, E proves it iff some fixed positive standard t admits a single **T-verified** algorithm obtaining the corresponding output from e and unary u (and k for Batch), given any public height-t bundle of Z101b, whenever u≥|e|+k+2 with k=1 for L₂. In the unaugmented T a proof already supplies the algorithm with no bundle. The T claim follows by finite term coverage since the matrix is open. For E and L₂ this is Z101b with a harmless increase of u. Here are the details for Batch.

If no t works then, by term coverage, T-models have an omitted batch with arbitrarily long such bundles. Compactness keeps e,k,u fixed and yields an infinite chain indexed by standard numbers. Take the cut through the bundle lengths. The square gaps make it PV-closed, the next length retains the preceding circuit and proof, and absence of a tuple is universal. As in Z101b any finite internal propositional problem compiles to SAT with a later exact length available. A success projects and a failed run gives EF refutation by the guarded proof generator applied to that record and question. Hence the cut satisfies Dec while omitting the batch.

Conversely in any E-model omitting one batch, use the internal SAT solver of L99a with parameters e,k. At each eligible represented length unroll this fixed polynomial procedure (with the parameters supplied) into a circuit. There can be no internal counterexample to it. Dec on the deterministic counterexample constraints supplies the EF certificate. Circuit and proof lengths need only be represented. Iterate a standard finite number of times, choosing each next multiple of three above the required square. This contradicts any such T-verified algorithm. The same unbounded records serve every competing program through u.

## Quantitative alternative

Take the matched pair (E proves L₂, PB fails) or (E proves Batch, Many fails). **There is one robust set of lengths S** such that for every fixed integer d≥1, eventually every eligible n in S lacks any record of cost ≤n^d. Simultaneously, for every fixed integer A≥1 and rational δ>0, eventually at every n of S some native table of marked size ≤n^δ solves all positive inputs through n^A. Use Q in the first case. In the second case use

    Qε(N) = (N+2+floor(ε floor(log₂(N+2))))²

for any fixed rational ε>0, eventually for that ε. In particular polynomial-size SAT search circuits actually exist on the hard lengths, even though all joint circuit/proof budgets of fixed polynomial degree eventually fail. Robust means containing [z,z^a] for arbitrarily large z for each fixed a. A short circuit with no short proof is allowed.

**Proof.** Fix the verified algorithm and t. At stage i≥2 set d=i. Write w=|e|+k+2. For any prescribed constant D the corresponding failure gives arbitrarily large w with no requested output through w^D. To see this, bounded w gives only finitely many pairs. Any persistent omission at a fixed pair would contradict truth of the E theorem in the standard structure, where Dec follows by ordinary propositional completeness.

Before selecting D fix an exponent c_i so that one table of marked size ≤w^{c_i} will solve all positives through w^{D−1}, for large w. For the first case take e. For the second use [D101a,b](../results/D/cycle101.md) with ε=1/i and b=w^{60i}. All table sizes and the formula lengths of every immediate batch, including those produced by a short miss, are bounded by w^{c_i} for fixed i. Take D>c_i+2. If every candidate has a Q_{1/i} miss through w^{D−1}, choose one for each. A short reply yields the prohibited batch. All long replies give distinct genuine Q-misses of e of lengths ≤w^{D−1}+h≤w^D. Hence a table with the asserted coverage exists. No algorithm selecting it is assumed.

Set a₁=i(c_i+2), a_{j+1}=i(2i+6)a_j. Use t intervals

    [w^{a_j}, w^{i a_j}],   1≤j≤t.

If each contains even **one** eligible length n with a record of cost ≤n^i, they form a bundle for u=w. The next lower endpoint dominates (2+n+2n^i)². The whole input length of the fixed algorithm, hence every output length, is bounded by a fixed power of w depending on i,t and the algorithm. Choose D larger than this exponent and i²a_t+2, before choosing e,k. Its output would contradict the omission. Thus an entire interval has no such records. On that interval the chosen table has size ≤n^{1/i} and coverage through n^i. Take the union of one such interval per stage, increasing w to separate them. This proves all assertions. Unroll the small table with a fixed polynomial overhead for the circuit existence claim.

A consequence of [X102c](../results/X/cycle102.md) is that an E proof at any one of its larger clocks suffices for the second case given failure of Many. A bare T proof paired with failure of its own polynomial bound is impossible by witnessing. Thus the conditional alternative measures a possible separation involving **additional completion**. It does not establish either pair of premises, an EF lower bound from P ≠ NP, or fixed-clock independence.

Compare [PI-90](intervals69.md), [Z101c](../results/Z/cycle101.md), [D97b](../results/D/cycle97.md) and [Fortnow–Santhanam §2](https://arxiv.org/pdf/1012.2034#page=3). The choice of arbitrary points inside separated intervals is essential. The isolated bad lengths in Z101c alone would not imply a robust set. Any failed model conversion or failure of the common intervals under the corresponding hypotheses falsifies the argument. No priority claim.
