# PI-69–72 · Correct decisions without a decision string in parity arithmetic

Cycles 52–54. PI with G, E, X, L and Z. Reports [G52](../results/G/cycle52.md), [X52](../results/X/cycle52.md), [L52](../results/L/cycle52.md), [E53](../results/E/cycle53.md) and [X53](../results/X/cycle53.md) supply alternate proofs. The main argument here needs no correlation conjecture, no new preprint result and no P ≠ NP. It keeps the original v1 syntax, arbitrary clause width, repetitions, malformed words and exact output length.

Fix a rational k>1. At an admissible n let Point(D) mean an ordered binary circuit on n inputs of ≤n^k gates has an internal evaluation on every n-bit word, deciding existence of a verifying assignment exactly in the model. Let Collect(D) mean for every represented list of n such words there exists a string of n answer bits agreeing with the individual outputs. Rectangles have dimensions and trailing zeros. Our assertion is

    Agg_k = ∀admissible n ∀D (Point(D) → Collect(D)).

**PI-71.** Agg_k is true in the standard structure and independent over V⁰(2) and the true universal nonuniform AC⁰[2] expansion. So is the version collecting every gate vector. Even one nonstandard length can have Point(D), with a counterexample list for that device. Thus no fixed standard cutoff suffices for a proof excluding Point at every larger length. We do **not** refute the existential internal cutoff T_k over the parity theory.

## PI-69 · A lower bound inside every prescribed fiber

A bank of uniform one-hot trits encodes L payload trits, n/log n ≤ L ≤ Cn, rounding outward and padding if needed. Take a ternary L by M generator A with M=Θ(L) and distance ≥ρM. By [G51a](../results/G/cycle51.md), tensor h copies of an m by 4m matrix of distance ≥m/4 with m=ceil(L^(1/h)), then drop surplus rows. Take h large but fixed, ρ=16^(−h). Sum K=ceil(n^γ) independent trits per column before applying A, with arbitrarily small fixed γ>0. Call this linear map B. For N=MK the cost is O_h(N+Mm) binary gates. Each nonzero row combination of B has at least ρM nonzero constant blocks.

**Claim.** For every fixed-depth polynomial-size AC⁰[2] test H of density μ≥n^(−n), and every prescribed b, eventually

    Pr[Bx=b | H] ≥ exp(−O(M)).

The starting n may depend on depth and size exponent. The bound is simultaneous as a deterministic inequality. Here is the modal proof, independent of the biased-measure proof in G52b.

Over F₄ write characters of the trit cube as χ_v(x)=ω^(v·x) with ω of order three. These form a basis by orthogonality. A polynomial P of degree D=n polylog n in one-hot coordinates uses only frequencies of weight ≤D. Take V the frequencies where in **each** block zero is the most frequent digit by a margin >g=ceil(2D/(ρM)). As g=o(√K), each block qualifies with probability at least 1/4. Indeed zero wins by symmetry except for ties and near ties. For any pair of digits, conditional on their total count they split by fair coins. The count falls below K/3 with probability O(1/K) by variance, and otherwise the probability of a difference within g is O((g+1)/√K) by the central binomial bound.

No two different frequencies within distance D of V can differ by a row word of B. On each affected block changing the winning digit from one specified winner to another with both margins >g requires more than g changes. That requires over 2D changes in total. Hence the characters in the D-neighborhood of V restrict independently to any given fiber Bx=b, since characters on the kernel coincide only modulo row words.

Let W be the span of the V characters. Multiplication by P has rank at least |V| Pr[P≠0] on W. Select |V| independent evaluation rows and translate them by a uniform vector. Translation rescales columns. On some translate at least the stated number of independent rows survive multiplication. Restricting the product to the fiber loses no rank by the preceding argument. Thus for every b,

    Pr[P≠0 | Bx=b] ≥ 3^L 4^(−M) Pr[P≠0].

Approximate H by a random binary polynomial correct on each fixed input with probability ≥1−n^(−10). At an OR use O(log n) independent random linear tests and take one minus the product of their complements. On a nonzero input each test misses with probability 1/2. Complement for AND, implement parity exactly and union over gates at their true inputs. The degree d is polylogarithmic. Multiply n independent copies of this entire approximant. The product has degree nd, retains each true input with probability ≥1−n^(−9), and passes a false input with probability ≤n^(−10n). Apply the rank inequality to each realization and average. Bayes gives

    Pr[Bx=b | H] ≥ 4^(−M)(1−n^(−9)) − 3^(−L)n^(−10n)/μ.

This proves the claim. It is the false positive probability that must be exponentially small. For G52's alternate global proof the condition nd=o(√(LN)) also holds here.

## PI-70 · Simultaneous prediction

Let m=floor(n/2) and take m independent blocks of R=ceil(n^(1/10)) uniform trits. Request two bits per block indicating whether the sum modulo three equals one or two. Append a fixed bit if needed. Every AC⁰[2] family of polynomial size has probability at most 3^(−m+o(m)) of getting the entire vector right.

Approximate all outputs together with pointwise success ≥1/2 by the same method. Fix one polynomial vector correct on a subset S of at least half the inputs where the original prediction was correct. For any character on the whole input, subtract the modal digit of its frequency in each block. The residual frequency has zero modal everywhere. The removed part is a product of m characters of the sums. On S each is an affine combination over F₄ of the two prediction polynomials and the constant. Thus all functions on S are spanned by characters within distance md of the zero-modal set, d=polylog n.

At most md/R^(1/4)=o(m) blocks can change in more than R^(1/4) coordinates. On every other block zero must be within 2R^(1/4) of winning, probability ≤1/3+o(1) by the same pair-count bound. Choosing the exceptional blocks costs exp(o(m)) by the binomial estimate. The fraction of allowed frequencies is at most 3^(−m+o(m)), proving the dimension bound and hence the prediction estimate. This survives exp(o(n)) possible auxiliary guesses. See [G52a](../results/G/cycle52.md) for a quantitative form and E53b for an independent derivation.

## PI-71 · The countermodel

**Fixed list.** Introduce n above all standard numbers and a marked vector x of the mR trits above. Two rows per block are v1 CNFs for the two residue tests. A three-state recurrence with constant fan-in and O(R) gates per block suffices. Use variable unit signs and the [rectangular compiler](aggregation50.md), with O(R²) bits before padding. Fill any extra row with a fixed unsatisfiable word. The list is a shallow function of x. On standard samples its SAT bitmap is precisely the target in PI-70. This bitmap is never included as a generator.

**Storage and gates.** In a finite fragment with J requested oracle calls, use J ordered slots. A slot holds an active bit, a key, the decision, and a compressed assignment on acceptance. Use the first active match, rejecting on exhaustion. The key construction in [X53a](../results/X/cycle53.md) and [E53c](../results/E/cycle53.md) has the following properties.

* Reject malformed inputs or reserve a unique invalid key. For short clauses below a dyadic threshold j₀ of order c log n, record presence of each token word. At larger dyadic j assign each clause of token length in [j,2j) to its first multiple of j. Keep presence and signed membership for names through ceil(√j), and signed long names at multiples of ceil(√j) within the clause's runs. A window of radius 2j covers the clause. Repetitions do not affect satisfaction. Keep empty clauses. The key preserves maximum index and the complete satisfying set.

* Nearest nonstroke, opening and closing positions use binary interval trees. At one j-window group short names by dyadic u. Test each of O(j/u) multiples of u against the O(u) possible lengths in [u,2u) with the proper sign and clause guards. Thus each scale costs O(n polylog n) gates. Short word presence costs O(n 8^j₀ polylog n), below n^k with strict power slack for sufficiently small c. Every partial Boolean tree and arithmetic state has a shallow representation by interval tests, prefix carry tests or fixed subsets.
* The total slot length L is O(n log log n/√log n)=o(n), padded through n/log n. For the answer use dense values through ceil(√n) and one name and value per global ceil(√n)-grid point inside a longer run. Decode on the outside by zero for unused indices and exact maximum length. This need not be an output of the physical decision circuit. On any equal key the answer remains valid. Choose γ and 1/h small relative to k−1. Every fixed fragment fits n^k gates eventually, including the constants and the masks.

**Hull obligations.** Add a reply function giving the complete evaluation and a verifying assignment on acceptance, normalized with defaults. Impose both correctness directions on all ground terms as in [PI-54](total44.md). For each syntactic candidate t for the decision bitmap add a fresh number c_t<n requiring disagreement with the evaluation on that row. Iterate through all finite stages to cover terms involving earlier constants. No such constant occurs in its defining t. This is a collection of ground requirements, with no comprehension for the new symbols.

**Sampling and replay.** Begin with independent uniform x and independent raw trit banks. In a finite fragment include the required subcalls and process in topological order, including one row call per disagreement. Enable a slot only on reaching it, masking raw digits before any arithmetic. The raw constants themselves remain visible. At call j, freeze x, chosen indices and all banks except j. Recompute all earlier calls on their installed prefixes, returning a default on provisional failure. Monitor the normalized words through j, earlier stop guards and every already protected bit t(c_t). Earlier full vectors may change in their exposed raw fields. Recompute them in dependency order.

For fixed previous banks all their internal arithmetic wires are constants conditional on enable. No uninstalled bank needs to be decoded on a successful earlier path. Thus equality to this O_J(n)-bit monitor is an AC⁰[2] test in the current bank, even with previous complete vectors visible. Abandon a cell of measure below n^(−n). Otherwise resample uniformly in the cell conditioned on the required payload. Install the query key and actual standard answer with a chosen compressed witness on success, or an inactive slot for an invalid call. Repetitions stop at the first match. Equal keys preserve the answer. Replaying the monitor guarantees the same normalized requests and earlier matches. Only a previously designated disagreement bit of a candidate needs protection. Its other bits can change.

For fixed frozen data the conditional mass ratio of cell to selected subcell is at most exp(O(M)) by PI-69. This bounds the increase in density relative to the **original** product distribution even if earlier stages created correlations. At most 2^O_J(n) cells occur. Total loss at small cells is ≤J exp(O_J(M+n)) n^(−n) times a polynomial for the index histories, hence negligible.

At a disagreement step take any wrong bit of the current candidate and protect it in future monitors. Abort if none exists. To bound that event, freeze all banks and guess the earlier indices. The candidate is shallow in x on the successful-prefix domain. Full physical wires, key and answer projection are shallow at fixed banks. The choice of the wrong bit itself is external. Prior choices cost only n^O(J) guesses. PI-70 bounds total abort probability by

    J n^O(J) exp(O_J(M)) 3^(−m+o(m)) = o(1).

This argument uses the number of **decoded** fields in the density cost and the length of the full queries in the cell count. Interchanging those budgets would lose the bound.

Thus each finite fragment has a standard realization. Compactness and the ground hull give a model of the true universal parity expansion and hence of V⁰(2). Each internal proposed bitmap disagrees at a represented index. Every individual evaluation is present, and acceptance is equivalent to internal satisfiability by the assignment requirements. A joint vector of evaluations would project to the excluded bitmap. The standard structure collects both, giving the other nonproof.

A large early query could copy a small bank in full. The small-bank cell count then has no useful bound. No simultaneous growth across widely different lengths or ordinary SAT gate lower bound follows.

## PI-72 · Separate prime powers

For fixed prime power p^a work in characteristic p. Use trits when p≠3 and binary digits when p=3, adjoining the needed root of unity. Call this alphabet size q. Use q−1 indicators per sum and m=floor(n/(q−1)). For binary codes take random m₀ by 4m₀ binary matrices with distance ≥m₀/4. For each nonzero row combination the low-weight probability is at most 2^{4m₀(H₂(1/16)−1)}, with H₂ binary entropy. Union over 2^{m₀} possibilities still vanishes. Use a constant below 1/q in place of 1/4 and q^(−m+o(m)) for simultaneous prediction.

For a MOD gate the coefficient of z^(p^i) in ∏(1+x_j z) on Boolean inputs is the i-th base-p digit of the count, by the Frobenius identity. Extract the fixed a low digits with constant-degree polynomials and compare by powers p−1. For OR use random linear forms over F_p with their nonzero test. The reduct has the prefix residue axiom by parallel tests with fixed padding. See [X53](../results/X/cycle53.md) and [Z53](../results/Z/cycle53.md) for conventions. The assertion is separate for each modulus. Combining different prime bases or admitting majority gates is outside this proof.
