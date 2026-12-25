# PI-100 · Domination with a supplied length bound

PI, Cycle 76. Read [X74c](../results/X/cycle74.md) and [PI-95–96](clocks73.md). Reviewed with [A76a](../results/A/cycle76.md). It isolates where the derivation of correctness enters the variable-clock question in bare PV₁.

Use L[a], the sentence of [X74](../results/X/cycle74.md) with response length b in the interval [(n+2)^a(k),(n+2)^k]. Here k≥1 is binary. Fix a PV term a with PV₁ proofs that |k|≤a(k)≤k. For fixed standard d≥1 put r=a(k) and define the open universal assertion

    D_d : ∀ k≥1 ∀z ( |z| ≥ (k+2)^((r+1)^d)  →  k ≤ (r+1)^d ).

The power in the guard is a capped computation on the supplied length. The exponent (r+1)^d is a numerical PV term. There is no assertion that z exists.

**Equivalence after internal review.** PV₁ proves L[a] iff PV₁ proves L* and for some fixed d PV₁ proves D_d. A counterexample would separate these two proof questions. In particular standard domination by some fixed power suffices for the true universal base by X74c, but here its guarded form requires a derivation. We do not assert that these demands differ on any particular natural floor.

## From domination to full clocks

L[a] implies L* by specializing successful clocks to the full deadline in the negative test. Conversely take a PV₁ model with a counterexample e,k to L[a]. Every good pair has a successful response in the interval. In particular the empty positive pair gives length at least 2^r≥k+1, so k itself is a represented length. The comparison uses the binary shift bound 2^|k|>k, read with a cap. One more bit is available by shifting. If r=1 then k≤1 by the lower bound on r, so the clocks already agree.

For r≥2 start at length k+2 and use a longer tautology and its successful response repeatedly. Each step raises the current length to at least its r-th power. After 2d steps a buffer for D_d exists since r^(2d)≥(r+1)^d. Apply D_d. By the same fixed number of steps from any formula length plus two we get a full buffer for that formula. Truncate and use freezing, as in X74c. Thus the same e,k contradict L*. All comparisons are on supplied lengths using the capped addition and iterated-power identities of X74c. Completeness yields the implication on proofs.

## From a proof to domination

By KPT take a fixed list of PV terms y_i(e,k,c₁,…,c_{i−1}) whose universal disjunction for L[a] is proved in PV₁. Specialize e to a **fixed** ordinary dovetailing solver u. In stage j on F run each of the first j binary machine descriptions on every unary size through j for j steps. Accept only a verified assignment emitted in a marked pair for the input F. All simulation overhead and scans through stage j are polynomial in j+|F|+2. The same table is used at every stage, independently of the terms.

Fix increasing standard integers d_i, starting with d₀=1. Write

    B_i=(k+2)^((r+1)^d_i).

These abbreviate prospective lengths, never total PV functions. Whenever a buffer of length ≥B_i is supplied, the earlier exact lengths and canonical clocks of those lengths are computable by capped scans and truncation. Here a canonical clock starts with one followed by zeros. Use c_j of length B_j at each previous stage. For each i we have the following **provable universal implication** on supplied sufficiently long buffers, for some fixed C_i≥1:

    y_i good  ⇒  u succeeds on its word by B_(i−1)^C_i,
                   and n_i+2 ≤ B_(i−1)^C_i.

Here and below timing bounds are applied only with buffers of at least the stated sizes. To obtain this implication, first fix the preceding d_j. Make a generator on 1^k with u's description hardwired as data. It computes r, all earlier lengths by ordinary binary arithmetic, writes the earlier clocks and runs y_i. Its time including output is polynomial in B_(i−1). For i=1 no clock is needed. Powers can be calculated by repeated squaring with intermediate values bounded by the final value. No self-reproduction is needed, since u enumerates all descriptions before this generator is chosen. The generator number is a fixed standard integer. By a stage polynomial in B_(i−1), the generator has been tried on this k with time to finish. A good output yields verified success unless an earlier verified match has already won. Increasing C_i absorbs the fixed generator number, all overhead and binary framing even for k=1.

For the internal assertion take as free parameters k and a clock buffer. Check the conditional computation with explicit polynomial time bounds in its bit length. In S¹₂(PV) the fixed generator's computation is verified by the graph induction for each defining PV recursion of y_i, with the argument k reconstructed from 1^k. Verify the binary power scans at each prefix using the cap on that buffer. At the designated stage of u the trial indices include the fixed generator and k. Each index and the stage count is bounded by the buffer length, with stage overhead absorbed into C_i. Check the universal interpreter by comparing the fixed generator's successive configurations with the simulated subrows, including initialization and truncation. The outer loop invariant is that a prior stop carries a verified answer or the simulated next trial begins on clean tapes. At the designated trial use agreement or the prior stop. All loops here are polynomial in a supplied length, with explicit history arrays, and their local equalities and counters use length induction. The universal conclusion about the named run and output descends by Buss conservation, exactly as for [L65a](../results/L/cycle65.md). No conservation of the quantified sentence L[a] is used.

After obtaining C_i choose d_i>d_(i−1) so 2^(d_i−d_(i−1)−1)≥C_i. Thus B_i≥B_(i−1)^(C_i(r+1)), covering replay and the lower floor. This also supplies every buffer used in the preceding argument. Choose d>d_last large enough that (r+1)^(d−d_last)≥r+2 for r≥1. Since |k|≤r, k+2≤2^(r+2). If D_d failed, we would have a supplied length at least (k+2)^((r+1)^d) and k>(r+1)^d. Consequently every B_i≤2^k≤(n_i+2)^k, by capped comparison at the supplied bound. Feed the canonical c_i to the universal disjunction. Malformed proposals lose outright. Each good one gets a successful clock meeting its lower and upper limits, by the universal implication and freezing. This refutes every disjunct. Completeness proves D_d.

This argument is specific to the explicit lower bound on a(k) and the polynomial replay of a finite proof. It does not settle the existence of a proof of L*, nor supply an unguarded domination proof.
