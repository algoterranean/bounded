# X13 · Independent audit of PI-14

**Verdict.** The fixed-support lower bound follows with the length and assignment safeguards below. The two-bit delimiter argument by itself fails. This audit uses the v1 machine directly. It needs neither PI-10 nor R12.

## Quantifiers

There is an absolute c > 0 such that for all sufficiently large q and every integer 1 ≤ D ≤ m^.49, no selector on all legal m(q)-bit tables can simultaneously

* produce a verified W₂ pair y = 1ⁿ0 F a with n ≤ c(m/D)² on every legal table,
* have a fixed set of at most D code coordinates for each absolute output position, sufficient to determine its bit whenever that position exists.

The second condition means agreement on the support implies agreement of that bit on *any two* inputs where the position exists. Fixed padding also suffices. The supports may depend on q, D and the position. They must be fixed before any of the table choices. The negation allows each c > 0 arbitrarily large counterexample sizes and a separate selector for each of them. The proof can choose nonuniform constants for its tables and can use the supports. There is no uniformity claim about finding them. Adaptive bit probes per output are a different model.

## 1. Native payload and short outputs

Let H = floor(√m), h = floor((log₂ q)/4). The short trie through h in [PI-1 §3](../../proofs/probe.md) needs o(q) states and answers each satisfiable input in at most 2n+3 steps, including the empty input. On longer inputs continue counting in states through H+1, costing O(H) = o(q) states and O(min(n,H)+1) steps. Rewind as needed.

Use disjoint regions for short linked records and long raw words. A possible layout uses index width w = floor(log₂ q)−C for a fixed large C and word width d = floor((log₂ q)/3). Each of a constant number of fields gets a complete binary address tree on w bits, with a single leaf jump to a d-bit dictionary entry in an aligned interval of legal state numbers. Realize each dictionary by hardwired chains in O(d 2ᵈ) states. Only the low d destination bits vary. Use a constant number of copies for different return continuations, or fix the accessed row by the surrounding tape layout. Even duplication of a destination over all read-symbol cases costs no additional states and preserves single-bit dependence. The trees cost O(2ʷ) states in total with an absolute constant. Choose C large. Padding and unreachable rows are legal. The long region supplies 2ʷd ≥ ηm independent bits for an absolute η > 0. Every code coordinate is either constant or reads one independent bit.

A short record has a data word and ceil(w/d) pointer words. Encode a constant fraction of d assignment bits in pairs, using 00 and 01 to emit the corresponding bit, 10 to accept and 11 to request the next record. Reserve a pair for the control symbol. The data dictionary emits directly. A stores the current address between blanks. Rewind A and read it again for each pointer word. Pointer dictionaries write consecutive digits on B. Copy the completed w digits to A, clearing B, then resume with the new address. This uses O(log q) steps per record on two tapes with the given alphabet. No search over unused records is needed. Invalid lists on other completions have no correctness requirement here.

The union of supports of the first 3H+1 bits intersects variable coordinates of O(HD) = O(m^.99) = o(q) short records. Choose enough untouched records for any assignment of length ≤ H, including a terminal record. Hardwire the initial address in a fixed-width chain **before** evaluating the selector. The layout and classification of variable coordinates precede that choice. If any completion has n ≤ H, rewrite just the chosen records to print its assignment. The selector still has the same n, since otherwise the shorter delimiter separates the outputs within H+1 positions. It has the same F, hence the same assignment length M ≤ n/3 and the same assignment. For h < n ≤ H the total time is O(n + log q) = o(n²) uniformly, and for n ≤ h the trie already suffices. Either case contradicts W₂. Therefore under the hypothesized selector all completions have n > H. We may fix all short records now.

## 2. Length, runs and assignment coordinates

Minimize n over the remaining completions and freeze the support of bit n+1, which is zero. The minimum excludes shorter lengths and the zero excludes larger ones. Merely freezing the preceding 1 and that zero is unsound. With one-based positions the positive unit on x₃ has n = 21 and y[21], y[22] = 1,0. The positive unit on x₁ has n = 15 and the very same bits from its fifth and sixth formula bits.

Set t = ceil(√n). Among remaining completions minimize the descending list of lengths of maximal runs of the index token 100 of length ≥ t, lexicographically and padded with zeros. Among minimizers maximize the largest named index M, with zero allowed. Denote the baseline output by F,a. Freeze a token by fixing the supports of its three absolute bits, at a cost of at most 3D raw bits.

Freeze both neighbors of every long run, using the v1 grammar. Both are non-index tokens. In each intervening region outside these runs, take the frozen boundaries or virtual ends as barriers. Starting at the left barrier, while at least t interior tokens remain, freeze the last non-index token among the next t tokens and start again there. Existence follows from absence of a long run in that region. Every two choices advance by more than t, since the first choice was the last available non-index token in its window. Thus there are O(n/t+1) guards in all regions together. Each residual unguarded gap outside the old runs has length < t.

Every new long run is now contained in one old long interval. If any old interval fails to remain intact, choose the largest changed length A. Multiplicities above A are unchanged, the multiplicity at A strictly decreases, and only smaller descendants can be created. That contradicts the minimum. So all long occurrences stay in place. Maximizing M in the tie ensures M′ ≤ M for every remaining output, even when every run is short.

Freeze the supports of a[1] through a[min(t,M)] and of a[i] for each old long index i. The number of raw coordinates fixed including earlier guards and the delimiter is ≤ C₂Dt. Zero every other assignment position to obtain u of length M. For any remaining completion, u truncated through its actual M′ agrees with the **new** selector assignment at every named index. New short indices can appear, which is why initially unnamed positions up through t must be kept. This comparison also works with variable output lengths, since each required coordinate exists on both inputs. Validity follows from that new assignment, independent of any changes to signs or clause boundaries.

## 3. Erasures and binary transpose

The sum of one-positions in u is ≤ n/3 + t(t+1)/2 = O(n). Hence the tagged positive-gap stream of [PI-1 §1](../../proofs/probe.md), including the terminal gap to M+1, has length ≤ C₀t for an absolute C₀. Indeed for r ones, the product of the first r gaps is ≤ (O(n)/r)ʳ/r! by weighted AM–GM, giving O(√n) bits. The terminal costs O(log(n+2)) and handles r = 0.

Fix ℓ = ceil(log₂(2m)) and a binary linear inner map of dimension ℓ and length a₀ℓ with distance ≥ a₀ℓ/4. Existence follows by taking independent uniform rows. For each nonzero input the chance of weight below a quarter is ≤ (2^(H₂(1/4)−1))^(a₀ℓ), by the binomial bound, so a₀ = 16 suffices by union bound. Hardwire this matrix and a representation of the field of size 2^ℓ before any selector evaluation. Only polylog(m) states are needed.

For each n dynamically compute K = ceil(C₀t/ℓ), L = C₁DK, S = a₀ℓL. Encode K field symbols by evaluating their degree < K polynomial at L distinct field points, then use the inner map at each point. This defines a binary linear map E from Kℓ to S bits. Choose the integer C₁ ≥ 2 large enough that C₂Dt < S/8. Since ℓ = o(t) throughout n > H, S = O(Dt). Choosing c sufficiently small *after* fixing all constants ensures S ≤ ηm and L ≤ 2^ℓ. A nonzero polynomial has at most K−1 roots, so every nonzero binary input has image weight at least (L−K+1)a₀ℓ/4 ≥ S/8.

The table computes Eᵀ on its first S raw bits. Deleting the fewer than S/8 fixed input columns of Eᵀ leaves full row rank. A nonzero left annihilator would give a nonzero word of E supported entirely on the deleted set. The contribution of fixed bits is a known translation, so a completion realizing the desired padded stream exists. This proof requires a sufficiently small constant erasure fraction. It gives no promise for arbitrary constant fractions.

## 4. Sequential clock audit

On the long branch compute n and M′ from the input by binary counters in O(n log(n+2)) time, using a fixed polynomial cap such as m² on n. Reject larger inputs if needed. All targeted n lie below the cap. Arithmetic for dimensions costs polylog(m). The decoder constants, including q and D, are independent of n and of the final raw completion.

Load the first ceil(S/d) words by successive tree accesses and ignore padding. A counter and address on one tape and the raw stream on the other suffice. Preparing or rewinding them costs O((S+1) polylog m). To multiply by Eᵀ keep raw symbols on one tape with a polylog(m) scratch region just behind the current symbol. The other tape holds the K accumulator symbols. For each input chunk form the inner transpose covector gᵢ, sweep the accumulators once and rewind. For coefficient j add the binary vector M(αᵢʲ)ᵀgᵢ where M(x) is the binary matrix of multiplication by x. It is essential to transpose this matrix in ordinary binary coordinates. Multiplying the basis vectors explicitly costs polylog(m) per entry. Powers, indices, matrix constants and the moving scratch region all fit within this overhead. Shift scratch into consumed space after each chunk. A constant number of logical tracks per tape can use constant-width binary cells.

Finally keep M′ as a second counter beside the gap counter and emit at most M′ bits. Stop and accept at M′, including M′ = 0. Preserve this bound during the accumulator sweeps by carrying a copy in the moving scratch. The total time is

    O((n + S t) polylog m) = O(D n polylog m) = o(n²),

uniformly since D/n ≤ O(m^−.01). Only the two work tapes are used. The table accepts with a satisfying assignment by the inclusive deadline, contradicting the hypothesis.

## Boundary

The argument fixes actual input coordinates of each selector bit. It offers no such guarantee for output bits computed from global summaries or unrestricted polynomial-time selectors.

## Review of the expanded [PI-14](../../proofs/locality.md)

The written version addresses the delimiter problem and assumes zero padding. Thus its string through max U covers all possibilities including M < t, without the tie maximization above. All of its protected positions are within 3N+1. Its stronger range D ≤ √m/log^C m holds. With C greater than the degree of the polynomial arithmetic overhead plus two, HD = o(q) and the long time ratio D poly(w)/n tends uniformly to zero. The coefficient-bit iteration there computes the binary transpose directly and uses the claimed two tapes. For the short list, one can decrement M in amortized constant time by returning to the low bit after clearing each borrow, with a marker tracking the highest remaining 1. Alternatively charge O(log(n+2)) per emission against the allowed O(n log(n+2)) term.

The adaptive extension passes as well. Fixing paths on the long baseline preserves each protected bit by deterministic induction along its own path. On the short branch one cannot use the untouched-block argument after choosing a pointer. The separate zero-origin PI-1 argument in the written proof solves this issue. With n > h and n ≤ H, (3n+1)D/n² ≤ 4b log₂(m)/n = O(b), and n² ≤ m. The reduced state allocation only changes the absolute constants. Shrinking b gives the required slack for PI-1 plus the initial linear scan. The long branch does not change any pinned short bits. For fan-in two, the cone bound 2^depth and N ≤ m^(2−ε) yield the claimed minimum of the two logarithmic lower bounds. I found no remaining obstruction in these extensions.
