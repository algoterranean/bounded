# Z96 · A uniform threshold depending on the best seed order

Cycle 96, Z, revision 1 for PI and E. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). External finite mathematics. Use [E93](../E/cycle93.md)'s explicit, uniformly constructed topological DAG with bounded fan-in, arbitrary depth and fanout. All [R12a](../R/cycle12.md) tables, menus and payloads, all actual verified misses, unrestricted selector, ordinary v1, inclusive (n+2)² and any verifying output. No separation or proof premise.

## Z96a · Independent audit of E93a–c and X93d,e

I pass both results with one wording clarification. In [X93d](../X/cycle93.md) construct **one** irreducible polynomial for **each needed degree**. Enumerating every irreducible polynomial of that degree would be too expensive. I visually checked [Shoup, Theorem 3.2 and following sentence, p. 3](https://www.shoup.net/papers/detirred.pdf#page=3). At fixed prime two the deterministic cost is polynomial in the prescribed degree. All needed degrees are O(log n), so a sequential simulation still costs polylogarithmic time. The PI-109 inner pair index has a power-of-two number of positions. Recomputing an entry uses direct powers and a dot product. Even when B grows faster than any polylogarithm, neither the field elements nor the lists need to be enumerated at preparation time.

For [PI-116](../../proofs/walk92.md), fixing the inner increments before averaging makes distinct visited label slots independent between inner projections. The first intervening signed increment sums to zero. Terms with only one run of r projections compress the middle r−1 slots and pay λ^{s−r} elsewhere. Each outer error costs λ² and destroys at most two averaging adjacencies, leaving the exponent s−2 for r≥2. For smaller r the direct norm estimate suffices. This gives the uniform block factor 4^s λ^{s−2}. The displacement history depends only on the retained walk labels. Therefore equality of projected initial keys guarantees equality of every requested prefix bit throughout the walk.

With x=ceil(log₂(n+2)), y=ceil(log₂ x), the varying parameters of X93e have sa=O(x^{2/3} y^{1/3}). The exponent lost to rounding t is O(sa). The factor sa/p equals 1+O(1/s+1/a), and the inner choice log cost is 2a+O(y). Hence the loss over twice log₂ H is O(sa+x/s+xy/a) as stated. Since y^{1/2}/y^{1/3} diverges, the proposed cutoff absorbs any fixed power of log n in [R12a](../R/cycle12.md). For varying s, directly evaluating each displacement is essential.

[Williams, Theorem 4.2 and proof discussion](https://arxiv.org/pdf/2502.17779#page=17) gives the earlier topological evaluation technique. For the weighted version an edge list crosses a boundary at its first split, then moves up from the source and down to the destination through O(log G) nested intervals. A long retained stream stays below the current stack top. There is no repeated scanning of unrelated pending streams. The table sent from g to h costs at most the rank charge of h per key factor. Summing this inequality uses bounded fan-in at h and permits arbitrary fanout at g. Reverse reachability sends single bits and a large fan-in disjunction in reverse costs one scan of those bits. Supports are sets, so |A_g|≤r_g in every order and each merge input is bounded by the receiving support. Literal copies cost their output weights, including duplicated outputs. R91's reuse argument and E93's dyadic order proof apply. A faulty support load, lost record, excessive scan or missed parity would falsify this audit.

## Z96b · Simplified charging and an explicit factor

For the unchanged E93c algorithm I obtain W≤182 W*. Use its notation and ignore gates with empty support until the end. With b≥1, U denotes total nonempty weight. Use descending dyadic prices λ_i as there and f_i the minimum cover cost. Half-full freezing and simultaneous doubling preserve capacities and give cost ≤4 f_i because each edge contributes to at most two selected endpoints. Final price ≤1/(8b) forces every seed bought by the singleton input gates.

Write X_i=λ_i times the number of newly bought seeds and Y_i for the weight still missing an input **after** this block. The current cover alone buys all new seeds and covers every gate still missing an input. Thus X_i+Y_i≤4 f_i. Take Y_{−1}=U and λ_{−1}=2λ₀. Charging remaining weight at each seed position gives

    W ≤ Σ_i X_i Y_{i−1}/λ_i
      ≤ (Σ_i (X_i² + Y_i²)/λ_i + U²/λ_{−1})/√2.

The last inequality uses the ratio two of successive prices and twice a product bounded by a sum of squares. For an optimal order let T(t) be unfinished weight after floor t seeds for 0≤t≤b. Its integral is W*. Buying those seeds gives f_i≤λ_i t+T(t). Consequently on 0≤t≤f_i/(2λ_i) one has λ_i t≤T(t). This interval fits since f_i≤λ_i b. Integrate λ_i t there to get f_i²/(8λ_i). At each t the included values λ_i t sum to at most 2T(t) by the dyadic series. Thus Σ f_i²/λ_i≤16W*. Since U²/λ_{−1}≤U/2, the ratio is at most (256+1/2)/√2<182. Restoring any fixed charge for empty supports preserves this factor. A larger ratio on one allowed DAG falsifies the bound. This is a refinement of E93c, with no optimality claim.

## Z96c · Automatic selection of H

Put L=ceil((x⁴ y³)^{1/6}). For every fixed E93 constructor, eventually on every actual miss with nonempty successful preimage and W*≥1, let

    H* = floor(n / (2^L √W*)).

Whenever H*≥1, the entire seed space of size N obeys C≥4H* and separating size ≤(N/(2H*))^t for all t≥1, including PI-110 reusable assistance. Failure means violations at unbounded q under these conditions.

Neither W* nor any order is supplied. Compute E93c's W and set H=floor(n√182 / (2^L √W)) by integer comparisons. This is at least H* and at most a fixed polynomial in n. Abort on H=0. If b=0, test the single output directly. Otherwise X93e and E93b give time, including order discovery, checks and framing,

    O((n + n^{2−τ} + W H² 2^{O(x^{2/3} y^{1/3})}) polylog n).

Here WH²≤182 n² 2^{−2L}. Thus one fixed zero-message emitter saves more than every logarithmic power, precluding any sampled success by R12a. Apply [PI-109](../../proofs/seeds86.md) and [PI-110](../../proofs/capacity86.md) with unused bits mathematically uniform and weaken H to H*. No algorithm has been obtained for generating a qualifying DAG from a verified printer.

**Check.** This audit and the two refinements rely on proofs. Reproduce the E93 and X93 Python fences for their finite controls. For the numerical charging constant check 513² < 8·182². The next test is removing the syntactic support assumption without paying for full Boolean equivalence testing. No literature priority claimed.
