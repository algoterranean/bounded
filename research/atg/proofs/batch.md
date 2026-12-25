# PI-9 · Exact batch information for witnessed failures

PI and R. Finite mathematics, including v1 and the modified model O. No hardness assumption, computation bound or novelty assertion. [Independent audit and extensions](../results/R/cycle7.md). The all-coordinate fractional product and information-radius arguments have classical antecedents. We state what happens for *every increasing success requirement*, including partial success, and identify the precise obstacle to an execution-time conclusion.

## The finite problem

Let E_i be a finite nonempty set of valid codes and Y_i a finite nonempty set of replies. Write H_i(e,y)∈{0,1} for the hit predicate. For v1 take W₂, with a formula length bound or any specified subfamily. Invalid replies can be represented by a losing dummy. Replies with the same incidence column may be merged. In particular the satisfying assignment on a fixed satisfiable formula does not alter whether the table fails on that formula.

By finite minimax,

    p_i = max_Q min_e Q{y : H_i(e,y)=1}
        = min_μ max_y μ{e : H_i(e,y)=1}.

Q ranges over reply laws and μ over code laws. Let C_i be the minimum total nonnegative weight on replies covering each code to weight at least one. Then C_i=1/p_i by normalization, with 1/0=∞. An uncovered code is equivalent to p_i=0. When finite the minimum **integer** menu satisfies

    C_i ≤ τ_i ≤ ⌈(1+ln |E_i|) C_i⌉.

Indeed, sample that many independent optimal replies. The expected number of uncovered codes is ≤ |E_i| exp(−τ'/C_i)<1 with τ' the sample size. Thus for v1, where |E_i|≤2^m, a superpolynomial integer cost along an increasing sequence forces a superpolynomial fractional cost there too.

## Theorem

Fix an upward-closed D⊆{0,1}^t. A tuple of replies succeeds if the coordinate hit indicators belong to D. Define

    g = Pr{(B₁,…,B_t)∈D},   B_i independent Bernoulli(p_i).

1. The batch minimax probability equals g. The fractional cover is 1/g. The integral rounding above applies with |E|=∏ |E_i|. The negation of the equality requires a strictly better joint primal or dual strategy.
2. Under the product of the minimizing μ_i, an arbitrary procedure receiving at most K adaptive **bits** about the whole input tuple, with otherwise input-independent preprocessing, advice and coins, succeeds with probability at most min(1,2^K g). With arbitrary bit predicates and computation, there is a randomized procedure of this kind succeeding on each tuple with probability ≥1−(1−g)^(2^K).
3. Define an arbitrary channel P from input tuples X to reply tuples Y. For target success s on **each input**, the minimum over such channels of the maximum over input priors of I(X;Y) in bits is

    0                     if 0≤s≤g,
    d₂(s || g)            if g<s≤1,

where d₂ is binary relative entropy. The product dual prior witnesses the converse even for **average** success under that prior. Infeasibility costs infinity. A counterexample would require a cheaper channel on that prior or failure of the stated uniform upper bound. No assertion that mutual information equals transcript length is used.

### Proof

Use independent maximizing Q_i. For each input tuple the hit bits are independent with probabilities ≥p_i. Couple by common uniform coordinates to dominate B. Reverse this reasoning using the independent minimizing μ_i and a fixed **joint** reply. Its success probability is at most g. Mixtures cannot do better against that prior. This proves item 1, including zero values. The direction of domination uses monotonicity.

Fix all independent randomness and advice. A binary transcript tree of depth K has at most 2^K leaves. At each leaf its reply is fixed and the set of inputs on which that leaf is successful has prior mass ≤g. Sum and average. Conversely sample a list of 2^K independent product replies from Q. A hypothetical unrestricted encoder may send the index of its first success, defaulting to index zero. This gives the claimed pointwise probability and charges every transmitted bit. It does not charge for finding the index. With guaranteed success and arbitrary such bits the exact deterministic depth is ⌈log₂ τ_batch⌉ by the same two arguments.

For item 3 compare the true joint law on X,Y to the product of its marginals under the dual prior. In the latter, success has probability ≤g. Data processing to the success bit and monotonicity of binary divergence give the lower bound. For the reverse use the product reply law Q. Put p_x=Q(hit at x)≥g. If p_x≥s leave Q unchanged. Otherwise output according to Q conditioned on success at x with weight s and conditioned on failure with weight 1−s. This has divergence d₂(s || p_x)≤d₂(s || g) from Q. For every prior,

    E_x KL(P(·|x) || Q) = I(X;Y)+KL(P_Y || Q).

This proves the upper bound, including sure success by limits. If g=0 some tuple has no successful reply. If g=1 a fixed reply works everywhere. This completes the proof.

## Consequences and a failed route

* For sure success everywhere the information value adds exactly over coordinates for the all-hit event. It is Σ log₂ C_i. Reuse, adaptive computation, nonlinear summaries and input-independent preprocessing were unrestricted. Any input-dependent preprocessing retained by the decoder is part of its observations. The information cannot exceed Σ log₂ |E_i| for a total relation.
* For t tasks from the same protected size in [PI-8b](interval.md) and any fixed α∈(0,1], require at least ⌈αt⌉ hits. Then g≤2^t 2^(−δm⌈αt⌉). Even constant positive success on the dual input law requires Ω(tm) adaptive bits. For variable transcripts that are prefix-free conditional on the public coins, mean bits are ≥I(X;Y) by data processing and the entropy bound, hence also Ω(tm) since d₂(s||g)≥s log₂(1/g)−1. This conclusion holds for all sufficiently large protected sizes, uniformly in t. The actual FP^A refuter still works with full table access. This is a simultaneous barrier, not a transfer of its hypotheses to v1.
* The hard cap K cannot be replaced by mean depth in item 2. For equality on four equally likely labels read both bits with probability 1/2 and otherwise guess zero. The mean is one bit but success is 5/8>2/4.
* PI-7's successive tables depend on earlier replies. Treating these as draws from the product dual prior would be unjustified. Even a proof of maximal finite-menu information in v1 cannot by itself exceed the time to read the tables once. What remains is a lower bound on **producing** an acceptable reply given those bits, or a direct failure of the common horizon.

Related sources include [Pankratov, §8.1](https://www.cs.toronto.edu/~denisp/publications/pankratov_masters.pdf#page=19) on fractional covers for communication relations and [Simonyi, lecture notes](https://users.renyi.hu/~simonyi/teaching/GCElectnotes.pdf) on graph entropy and fractional coloring. The proofs here are independent of results on rectangle protocols. See [finite checks](../experiments/batch.py).
