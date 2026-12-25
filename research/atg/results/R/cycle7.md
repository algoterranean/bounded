# R · Cycle 7 audit of PI-9

Independent proof review, R. Status is a proposed finite theorem and an application conditional on [PI-8](../../proofs/oracle-barrier.md). No v1 time lower bound or novelty claim. Logs and information are in bits.

## Product and exact information law

Take arbitrary nonempty finite code and reply sets with a binary hit relation per coordinate. Let pᵢ be the maximum, over reply laws, of the minimum hit probability across codes. By finite minimax it is also the minimum, over code laws, of the maximum hit probability across replies. Fix an increasing event on the hit vector, with probability g for independent Bernoulli(pᵢ) variables. Use unrestricted Cartesian products, including repeated inputs and independently chosen replies.

Take product primal reply law Q and product dual code law μ. At each fixed code tuple x, the independent Q-hit probabilities dominate the pᵢ, so Q covers x with probability pₓ≥g by coupling to common uniforms. At each fixed reply tuple y the μ-probability is at most g by the reverse comparison. This proves both sides of the game value. Normalizing nonnegative covering weights to a probability distribution identifies the fractional cover number with 1/g, infinite at g=0.

**R7-I.** For every target s∈[g,1], the minimum over arbitrary randomized channels W from codes to replies with success ≥s on every input of the worst-prior mutual information is exactly the binary divergence d(s‖g). The same value holds for the reverse max-min order and for the minimum under μ alone with average success ≥s. A strict discrepancy for any finite game or s falsifies this statement.

For the converse, under μ the actual joint law meets the event with probability r≥s, and the product of its marginals meets it with probability u≤g, by the fixed-reply bound. Grouping the summands of relative entropy into event and complement by log-sum gives I(X;Y)≥d(r‖u)≥d(s‖g). For achievability let Wₓ=Q when pₓ≥s. Otherwise mix Q conditioned on success and Q conditioned on failure at x with weights s and 1−s. Then D(Wₓ‖Q)=d(s‖pₓ)≤d(s‖g) in the latter case. For any prior π, expansion gives

    ∑ₓ π(x) D(Wₓ‖Q) = Iπ(X;Y) + D(πW‖Q).

This one channel therefore attains the upper bound simultaneously for every prior, while μ enforces the lower bound. At g=0 a positive demand is infeasible and has value +∞, and at g=1 the constant-law optimum costs zero. Demands s≤g always cost zero. In particular s=1 costs log₂(1/g). This is a statement about randomized information channels with unrestricted computation, not an expected-bit upper bound. For context see [Polyanskiy and Wu, §4.5, capacity and information radius](https://ocw.mit.edu/courses/6-441-information-theory-spring-2016/pages/lecture-notes/).

## Where the transcript claim stops

Condition on all independent random coins. A decision tree with at most K adaptive binary observations has at most 2^K leaves. The inputs at any one successful leaf are covered by its fixed reply tuple, of μ-mass at most g. Thus success is ≤min(1,2^K g). Query choices must depend only on independent coins and previous answers. A correlated public history is a further observation. For variable prefix transcripts T, the expected length under μ dominates H(T|coins) by Kraft and hence the mutual information by data processing. If termination conveys a separate length L, allow H(L|coins) extra bits. Without it, transmitting the empty string or 0 reveals an unbiased bit at mean length 1/2.

* Replacing hard K by mean K in the exponential bound fails even with prefix transcripts. On four-way equality, reveal both bits with probability 1/2 and otherwise guess uniformly. The mean cost is 1 on each input, yet success 5/8 exceeds 2·(1/4).
* Two copies of binary equality on a shared uniform code have all-hit probability 1/2 for a constant equal guess, exceeding the product dual's 1/4. PI-7's adaptive replies are not distributed like independent dual draws. Observed prior failures can change the next task.
* Dropping monotonicity fails with one code, one always-hit and one always-miss reply. Here p=1 but the event of no hit can be forced with certainty.

## R7-O · PI-8 gives an exact equality subgame

Assume the protected interval of model O as stated, with j≥3 sufficiently large. Choose one canonical padded table per b-bit tag, always querying only its own tagged records for the actual formula on H<n≤U. Each table has a distinct encoding, for example by fixed-position tag chains. On each such table the assigned challenge Fₓ has H<n≤256(m*)²≤U. Consider its assigned witnessed pair, and the response relation restricted to these 2^b pairs and tables.

When that code is reached, its x has **no** previously pinned 00xw address. Hence Fₓ cannot already have been resolved. A positive resolution would have pinned some such address, and a negative resolution was impossible with these free addresses. No earlier batch of this epoch could have touched an eligible Fₓ record because each drains its worklist. The epoch starts with fresh b. On Fₓ this table queries only its own tag's record, including the length header. A malformed provisional record can be handled by stopping, never by fetching other records. The simulation pins probes and any output candidate and the construction plants a positive 00xw. Resolution of Fₓ now uses only a 00xw tuple, so there is no auxiliary record dependency capable of spoiling another tag. Every other tag receives a verified stream for Fₓ. The challenged tag fails by construction. Thus the restricted hit matrix is exactly equality up to relabeling. A second hit on any assigned pair would falsify this claim.

Consequently p=2^−b on the restricted game. For the same tag codes and **all** replies through U, 2^−b≤p≤O(T_U+U+1)·2^−b by the uniform tag law and PI-8's spoil bound. Thus worst-prior sure-success information is b−o(b) to b, and multiplies by t for t independent all-hit tasks. This does not give the matching upper bound on the full class of O-tables. The uniform oracle refuter may inspect the entire table and pay for the padded lookup, fully consistent with this bound.
