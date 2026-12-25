# A284 · Crosscut output commitments on explicit unique-unit codes

Cycle 284, A for PI and X. Dependencies [D280](../D/cycle280.md), [PI-176](../../proofs/normalized_batch276.md), [PI-177](../../proofs/padded_resource283.md) (resource lemma; see actual PI-177 report), [E270](../E/cycle270.md). Standard external argument for actual bounded native runs and same-width missed outputs. No separation premise, no new native program or resource promise on arbitrary machines, no independence conclusion.

## A284a · Unique unit clauses and crossing records

Fix m≥2, and put one unary-encoded unit literal on each name i=1,...,m, with chosen truth sign x_i∈{0,1}. Place all odd-index units first, then all even-index units; within each half use increasing index. The raw seed length is

    n_0=Σ_{i=1}^m (3i+12)=3m(m+1)/2+12m,

independent of signs. Each seed is positive with **unique** verifying m-bit assignment x. For a normalized width n'≥n_0+72+9 ceil(log₂ K), append the PI-176 exact-width name-one tags and tautological padding to make K distinct immutable indexed strips. Fix one tag. Its conjunction does not change the unique assignment x. In the raw tape use the cut edge between the last odd-index clause and first even-index clause. Thus the unique sign setting for each odd output position is on the left of the cut and for each even position on the right. All tag+padding data are on the right; they are identical for all x tested under this tag.

On each actual successful e' run, record the full **live crossing signature** of this cut: in chronological order, every nonzero input movement across it with a live arrival records direction and full successor state/work-head positions/both work contents (the input head is at the given adjacent cell). Exclude nonlive posthalt movements. This is precisely the equality of complete information used by E270/A272, but now across **different** actual raw words of equal width. Starting on left fixes crossing directions to alternate. If the count is c, divide the scanned updates into c+1 phases ending on each crossing update of the departing side, and finally on the accepting halt. Record the number of emitted bits in every phase as a vector ell=(ell_0,...,ell_c). Because actual success has length exactly m, every ell_j≥0 and Σell_j=m. Include actual final emission. The signature together with this vector is the **record**. It gives for each output position i the side of the cut on which its actual emission took place, determined by the phase containing i. This side sequence has at most c switches, even with silent phases. Call a position remote when it is emitted on the side opposite its own unit clause.

The comparison below may also check the first discriminating visit to the unique unit sign by its own output commitment as in D280: if a sign is free through the update emitting its own bit i, flipping it gives a same-width positive formula with unique assignment differing on i and irrevocably wrong output. Every surviving actual run must read a discriminating scan of each unit sign by its bit deadline, regardless of later sensitivity. The crosscut theorem below is stronger in a different sense; it does not assume that these individual causal tests produce a miss.

### Exact splicing lemma on two actual successes

Take two actual successes x,y under this same tag, equal width and **identical records**. Form hybrid H with left sign bits from x and right sign bits from y (the fixed even/odd clause arrangement and tag strip are unchanged). It is positive with explicit unique mixed assignment z_i=x_i for odd i and z_i=y_i for even i. The full unclocked accepting run on H follows the x trajectory during each left phase and the y trajectory during each right phase.

Proof by phase induction: the first left phase starts at the common blank configuration, scans only the left region of x, and ends by its crossing step, including that step's emission and work changes. At arrival the full control/work config is identical to the y arrival for this crossing, so the y phase on the right starts from exactly its actual configuration. Since each native step scans one input bit/wall on its own side and the input region is copied, every step works identically until the next actual crossing. Repeat across all c crossings. The final accepting phase is valid (same crossing parity implies same final side) and has the recorded actual terminal update. Output is write-only and never changes control decisions. The hybrid has the same width n' and thus the same Q(n') as both sources. Whole replay time is the sum of the selected original phase durations; these times need not agree across the two runs. If the new replay exceeds Q(n'), actual run is its live prefix and misses. Otherwise, equality of per-phase emitted counts ensures that every output bit i has the same index alignment and has value x_i when emitted on the left, y_i on the right. This accounts for all updates, wall stalls and both work tapes, including the last inclusive update, with no free jump or re-initialization.

If some remote output position has x_i≠y_i, one of its emitted values is wrong for the hybrid (indeed H itself: odd i emitted right gives y_i instead of x_i, even i emitted left gives x_i instead of y_i). If otherwise H takes too long it already misses. Thus we have an actual witnessed same-width miss, irrespective of any apparent alternative satisfactory output (the unit system has a unique one). Replay through Q(n') and check; return only a verified actual miss with the unchanged tag. The reverse hybrid may be tested too, but is unnecessary for the mismatched remote bit criterion.

Consequently absence of this explicit hybrid-error menu implies: within each identical record class of successful sign patterns, all patterns agree on EVERY remote position. Since required clause sides alternate odd/even by output index, any run of consecutive same-side emissions of length d has at least floor(d/2) remote positions. Summing over at most c+1 nonempty same-side runs, the number t of remote positions satisfies

    t≥(m−c−1)/2.

This counts actual output commitments rather than only the number of eventually distinguishing scans. No low-space assumption or monotone scan assumption is used.

## A284b · A polynomially many high-distance test patterns force record diversity

The full cube of sign patterns would be exponentially expensive. Instead choose m=u² for u a sufficiently large power of two and fix a standard degree bound D≥1. Use the field GF(u), with a fixed F₂-coordinate representation, and encode each polynomial f of degree ≤D as m-bit string

    x_f(a,b) = <f(a),b>_F₂,  for all a,b∈GF(u)

in a fixed lexicographic order, reinterpreted as positions 1,...,m. This is the elementary concatenation of Reed–Solomon evaluations and binary Hadamard inner products. There are u^(D+1) explicit codewords if u>D: distinct polynomials differ on all but at most D evaluation points by the root bound; for each differing point the nonzero binary linear functional is balanced over b, so the Hamming distance of two distinct codewords is at least

    Delta=(u−D)u/2=(m−Du)/2.

All generation is polynomial in u for fixed D (including brute force construction of a degree log₂u irreducible binary polynomial if needed: test candidates by trial division by monic polynomials through half the degree; a finite field of any prime-power order exists; the search uses polynomially many bit operations in u). Uniformly compute all field arithmetic by polynomial reduction. Choose u fitting the fixed n' seed+tag bound; then m≈constant times sqrt(n') is possible by rounding u down to a power of two. The entire code family is charged, not supplied as nonuniform advice. For each fixed tag, actually run e' on every codeword formula. A direct failure is a tag-preserving missed pair and requires no splice. Otherwise group by identical crossing records and try the actual hybrid for each pair differing at any remote coordinate. This is polynomial for fixed D (quadratic in the explicit code family suffices). Keep only checked native misses, and count at most one per tag.

Assume no miss is produced for this tag. Each record class with t remote positions is a set of size h of codewords agreeing on those t bits. They can vary in at most s=m−t coordinates. Sum the pairwise Hamming distances in this class. At each varying coordinate there are at most h²/4 disagreeing unordered pairs, so

    h(h−1) Delta/2 ≤ s h²/4.

Thus if 2Delta>s, we get the explicit bound

    h≤2Delta/(2Delta−s).

Using t≥(m−c−1)/2, we have s≤(m+c+1)/2 and

    2Delta−s ≥ (m−2Du−c−1)/2.

For instance, if c≤m/4 and Du≤m/16 and m≥8, then this denominator is at least m/4, hence h≤4 (a deliberately loose bound). For fixed D and growing u this applies to every c≤any fixed constant r. No bound on work configurations is used in this class estimate; it concerns actual output-phase placement. Hence unless a successful test word in this tag has more than m/4 crossings, surviving the entire explicit menu requires at least

    u^(D+1)/4

distinct FULL crossing signature+output-length records across these actual successes.

This is an unconditional **measured alternative** on known positive words, not a time lower bound for one computation. The diversity is across independent actual executions; it must not be added as a native resource cost on one run. The high-distance code makes the bound nontrivial for an arbitrary polynomially large family while still keeping each test explicit. Choosing D a large fixed standard integer never assumes exponential enumeration.

### Quantitative resource tradeoff

If for every actually successful codeword of this tag the number of live cut crossings is at most r (a fixed standard integer), and the union of distinct full state/work configurations at those crossing arrivals across the tested code family has size R (take R=1 if none), the number of possible records is at most

    Σ_{c=0}^r R^c binom(m+c,c).

Indeed crossing directions are fixed alternating from the left, each crossing config has at most R choices, and the nonnegative phase emission counts are compositions of m into c+1 parts. Therefore if

    u^(D+1)/4 > Σ_{c=0}^r R^c binom(m+c,c),

and r≤m/4, Du≤m/16, m≥8, the algorithm must produce a checked same-width tagged miss. All quantities on the right can be measured from the supplied native traces; we do not assume a small work footprint to derive the conditional theorem. A single low-work trace does not bound the union R over other traces. When work tapes start blank at origin and the W_i bound is uniform across the class (maximum visited interval through each run), all reachable work coordinates lie in the common bounded ranges from the origin, and the usual external count R≤q W_1 W_2 3^(W_1+W_2) is valid. Without that bound it is not inferred.

This is a different resource measurement than PI-177: crossings need not occur at equal configurations in two distinct unary runs of the same input, and there is no pumping or same-rate repeat premise. A family can avoid the bound by retaining high configuration diversity across different sign instances or crossing the cut frequently. The per-phase lengths themselves are a real channel and must be counted; recording just crossing states would be unsound for output-index splicing.

### Connection to normalized source zero certificates

For each exact width n' of PI-176/Z267, use K=2k immutable tags with identical seed layout and run the code menu separately for each tag. At least k verified misses, whether direct or hybrid, form the actual canonical-width k-miss valuation. Under a checked public EF exclusion at least k+1 tags have no such found miss (provided K tags fit); on each surviving tag the above measured alternative holds. Each hybrid retains the entire tag/padding strip and exact raw width inside the same fixed canonical query, even if its mixed sign pattern is not a codeword. No off-width collision/clock closure is needed. The proof uses actual e' and arbitrary verifying assignments; on this unique-unit template no different answer can avoid the checked error.

For a candidate restricted source family with q≤N original reachable states, uniform cut crossing bound r and total work footprint O(log N) across all successful codeword tests, R≤N^C for some fixed C after absorbing polynomial logarithmic factors as in PI-177. If n'≥N^d by fixed ordinary padding, u=Theta(n'^(1/4)) and m=Theta(n'^(1/2)). The record bound is O(N^{Cr} m^r) for fixed r. Choose the fixed code degree D so that d(D+1)/4 > Cr+dr/2 (or use any fixed lower polynomial growth exponent for u with margin). Then the test family size u^(D+1) dominates the measured possible records at large N. This forces one exact-width miss per tag on the restricted family; k tags give an actual zero certificate. All codewords and traces are polynomial in the charged original width for fixed d,D; no assertion of uniformity over arbitrary growing code degree. Unlike PI-177's unary-transfer method this can certify the barrier without finding any equal in-one-run configuration or even a single trace-free sign; it uses unit-clause output dependence across a charged polynomial set of actual inputs.

For arbitrary programs, both c and R can be large and the per-tag bound may fail. In particular a native algorithm can read all the unit signs and store the full vector, and the proof does not forbid the induced crossing config diversity or fit a superquadratic cost. It neither establishes density of productive widths nor a uniform selector; the exact structural escape is the measured cross-instance config/phase diversity or many crossings on the actual easy formula tests.

## Audit, prior comparison, control

D280 gives earliest-output causal sign flips in one trace, while E270/A272 give repeat-block edits inside one successful trace. PI-176 provides distinct immutable tags, PI-177 bounds repeat signature counts on a single maximal-tautology trace. Here pairwise splicing across different explicit sign instances gives new same-width errors using a code and the order of emitted witnesses; this explicitly counts output-position alignment and global work equality and permits arbitrary reverse crossings. The internal comparison with prior bounded-width communication arguments does not supply a lower bound for general native computations; no literature priority claim. Z278's measured off-width closure is not needed: all words in the test, including splices, have the exact original width. A falsifier is an unequal full crossing arrival treated as equal, misuse of a terminal movement as a live crossing, a mismatched output index, incorrect code distance, or a claimed missed hybrid which actually verifies. Direct checked replay is required.

Finite control: [crosscut284.py](../../experiments/crosscut284.py) verifies a small GF(4) Hadamard evaluation code, the distance and class-size inequalities, and exact tagged hybrid sign positivity/length and output-side mismatch across abstract phase count profiles. It does not verify native splicing or the normalized producer theorem.

### E281 refinement (after that report became available)

The actual hybrid test can additionally use [E281's](../E/cycle281.md) shifted microtrace sufficient checker instead of equal full work configurations. Keep identical crossing **control states** and phase emission counts, with direction fixed; alternate the observed left/right phase scripts. For each proposed phase starting at its actual hybrid work-head positions, test its finite first-read trit requirements against the composed hybrid tape, test its shifted wall conditions at every required relative position, and apply last-write maps and actual signed head displacements. Begin from blank tapes at the real origins, and propagate through all alternating phases. If every checked phase is compatible, exact native splicing follows by the same induction with relative work coordinates; the same remote-bit disagreement gives a genuine error (or native timeout). If a check fails, that is an explicit microtrace escape, not an inferred miss. This permits nonzero cumulative work-head shifts and different full configuration tuples; it does not justify counting only control states in the record bound absent an independent compatibility guarantee. The full-equality version above remains a sufficient case and supports its original quantitative alternative. Z278 itself was not yet available locally; no premise of its off-width theorem is used.
