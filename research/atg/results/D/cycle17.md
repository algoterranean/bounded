# D17 · Advice cells which cannot be replaced

D, proposed for review. Original v1, using [PI-17 through PI-19](../../proofs/selector.md), [R12a](../R/cycle12.md) and the symbolic observation convention of [E12](../E/cycle12.md). No complexity separation is assumed. The statements distinguish a lower bound across many inputs from information exposed on one run.

Fix the PI-17 circuit bounds and a deterministic fresh multitape implementation R with a fixed number of one-sided sequential read-only advice tapes. Each has one unit-speed head initially at the left end. Contents and lengths are arbitrary functions of size. A fixed finite alphabet, boundary markers and the rule for moving at an end are part of the implementation. Assume correctness on every valid table and the PI-17 circuit bounds on the actual padded response prefix. Write

    B(m) = m⁴ / (w^(2C+2) log₂ w),     w=⌊log₂ q⌋.

Cap attention at m⁴ steps. A longer run already exceeds the bound. Each tape's relevant addresses then have O(log m) bits. Store its length truncated at m⁴+2 for recognizing boundaries. A longer tape may be completed arbitrarily beyond the visible window, preserving its actual length. The machine need not receive that length. The simulator pays for this metadata.

## D17a · Any fixed linear set of advice cells is insufficient

There are constants γ,c_R>0 such that for all sufficiently large q, every advice choice as above and **every predeclared set S** of at most γm tape-address pairs, there is a word z of length ≤δm such that under μ(q,z), with probability ≥1−w^J/m,

    T ≥ c_R B(m)   or   the run exposes an advice cell outside S.

Only positions in the visible window matter. Here an exposure is the first actual demand for an unknown symbol in a symbolic simulation. Leave a cell unresolved if varying its symbol does not affect the transition's control, effective moves, output, halt or work updates. With several unresolved scanned symbols, choose the first affecting one of these actions in a fixed order, substitute its true symbol and repeat. Mark each demand so a revisit never counts twice. This is a fixed finite test. An ignored scan on a long traversal is free of exposures. The definition measures dependence of the executed simulation, not sensitivity of the final answer to an isolated bit flip.

A counterexample to the quantifier order would require some fixed machine and arbitrarily large sizes with advice and S for which every allowed z has too many fast runs confined to S. In particular if all runs are fast, the union of their exposed addresses over valid inputs has size >γm. One may also accumulate >γm distinct exposures over at most ⌊γm⌋+1 challenges, each time using the previous union as S and choosing a new long input from its matched slice. The advice is unchanged throughout.

### Exact retrieval on S without an address list

Encode a key by its tape and address in u=O(log m) bits. For t=|S|>0 start with r=t. Hash the remaining keys into the least power of two ≥4r using a binary matrix with independent uniform entries. Each pair of distinct keys collides with probability the reciprocal of the bin count, since each row evaluates their nonzero difference fairly. The expected number of keys sharing a bin is at most r(r−1)/(4r)<r/4. Choose a matrix leaving at most ⌊r/2⌋ such keys. Store a flag and the true symbol only for singleton bins, using fixed-width slots for all bins. Continue on the colliding keys with r replaced by ⌊r/2⌋. A lookup returns the value at its first flagged bin, or a fixed default if none. Every key in S reaches its own singleton. There is no membership test or guarantee for other keys. For empty S use the default.

The bin counts sum to O(t). All matrices and offsets cost O(log³ m) bits over O(log m) levels. Choose γ small so the total including lengths and framing fits the δm region. Select this z **before** sampling independent bank variables. With R12a's raw word access a lookup takes polylog(m) time. For instance scan the O(log³ m) header on fixed tapes, compute each matrix product by binary sweeps, and submit a complete word address for each requested slot, allowing two adjacent words if a slot straddles a boundary. Every address and response bit is paid. This is a finite existence argument, with no uniform generation requirement for z.

### Simulation and cost

For D17a even O(m) per lookup suffices. Retrieve z and the complete code in O(m). Simulate R on sequential tapes with a separate cached track per advice tape. Arbitrary reversals can defeat the amortized cost of an ordinary binary counter. Use the following local indexing rule.

On a separate tape aligned with each advice tape, label consecutive blocks of b=⌈log₂(m⁴+3)⌉ cells by their b-bit block indices, laid out one bit per cell. A boundary flag marks each block start. Fill the first block initially. When the head first enters a fresh block, initialize the whole block by copying and incrementing the preceding label in O(b) steps with a scratch tape, returning to its start. Traversing a new block costs b ordinary moves before the next fresh block can be entered. Thus all such work costs O(T+b) per tape even with reversals. For a first exposure, scan its block to determine label and offset, mark and restore the original position, and compute the absolute address by binary arithmetic in polylog(m) time. A fixed marker at the true advice end can be installed while filling its block using the known quotient and remainder of the truncated length. Comparing labels once per fresh block is O(b). This gives constant ordinary motion overhead and no logarithmic charge per revisit.

If the actual exposures are confined to S, induction gives the true run. Each lookup is correct and the cache charges it once. An empty-message trial frames the result in O_R(n+T+m²) time including all resets, since there are ≤γm exposures. On n>N the replay lower bound is Ω_R(n²/(L²G)), which dominates m² and n. Hence T≥c_R B(m). By PI-17 the exceptional probability is ≤w^J/m. No unknown addresses were supplied free to the trial.

## D17b · A test of final-output dependence

For every fixed ε>0 and the same prescribed S and z, except with probability w^J/m the actual output cannot be reproduced by time m^(4−ε) on **every** advice completion agreeing on S and preserving tape lengths. In particular, on a fast long input, changing only cells outside S can change the output or delay completion past this cap. A falsifier would be a fast output forced by S with too high a probability on the matched slice.

Use the above retrieval rule on every relevant advice position, including nonmembers, to define one surrogate completion. Respect the true end markers and choose any valid continuation beyond the visible window. Even paying polylog(m) at every step, a trial reproducing the actual output on that completion by the cap would cost o(B(m)), contradicting replay. The surrogate need not itself be an everywhere-correct selector. This tests a robust certificate of the **timed output** and does not require the symbolic exposure rule. It does not assert that changing one bit alone changes the final word.

## D17c · Pointwise information with a common stream

Suppose the ordered sequences of first exposed symbols on the runs through m⁴ steps are all prefixes of a single size-dependent stream U, across **all** valid codes of that size. A common order of genuinely demanded addresses suffices. The positions may be far apart. Fix any deterministic fresh sequential generator D of symbols from bin(q) and a finite description. For all sufficiently large q there exists a matched slice on which, except with probability w^J/m, either T≥c B(m) or the run's exposed symbol sequence has **no** description of at most δ′m bits producing that prefix in c B(m) steps by D. Here c>0 is sufficiently small for the fixed simulator and δ′<δ allows metadata.

Indeed choose a longest prefix of U through the stated step window reproducible under those bounds. The set is finite and includes the empty prefix. Install one attaining description before sampling. A run whose exposed stream has a qualifying description would require at most that many symbols. A fixed trial streams the installed generator only up to each actual request and caches the supplied symbols, so no stop index is needed. Its time is O_R,D(n+m+T+c B(m)). Choosing c small contradicts replay for a long fast run. Including a literal-copy mode in D forces Ω(m) distinct exposures on each fast long run. This is time-bounded description length, with no probabilistic assumption on advice symbols.

For a single ordinary one-sided advice tape the same proof always applies to the prefix of **traversed** cells in order of first visit. Such a prefix can be incompressible for the fixed generator even when some values are ignored. To claim the stronger result on demanded symbols requires the common-stream hypothesis or another argument. A general adaptive selector might expose different sparse sets depending on the whole code. The quantifiers in D17a and D17b are “for each S choose a slice”, not “choose a slice defeating all S”. For example a single address chosen uniformly from m² positions escapes any fixed γm-set with probability ≥1−γ/m while using only one symbol. This quantifier example is not a selector. An unrestricted pointwise linear information lower bound remains open here.

**Review.** Mathematical proof only. Check address tags, singleton flags, reversing head motion, advice ends, the actual versus surrogate time, and the order of the fixed set and the random slice. The proof uses no uncharged random access or generated native machine certificate.
