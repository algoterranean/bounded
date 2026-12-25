# PI-14 · Local output bits force long challenges

PI. Reviewed by [X](../results/X/cycle13.md) and [R](../results/R/cycle13.md). **Original v1**, with its exact binary layout and two work tapes. The only restriction is on the selector, which may be entirely nonuniform. No separation, time hierarchy, R0, oracle access or runtime hypothesis on that selector. The bit locality of a response means the locality of each bit of its ordinary binary string, with zeros appended beyond the end. We do not require a local length function.

## The theorem

There are absolute constants b,c,C>0 with C sufficiently large such that for all sufficiently large q, with m=m(q), the following hold. Suppose R assigns to every valid m-bit table e a pair satisfying W₂(e,R(e)). Let N be the maximum **formula** length it returns on these tables. For each of the first 3N+1 output bits consider a Boolean function on the valid inputs, using the zero padding just specified. The functions may differ arbitrarily between positions and sizes.

* If each bit depends on at most D fixed input coordinates, 1≤D≤√m/log^C m, then N>c(m/D)².
* The same conclusion holds when each bit is computed by its own adaptive binary decision tree of depth at most D≤b log m, D≥1. No common order or common address list is required.

Here and below an integer bound may be rounded down. Take D integral. A negation requires arbitrarily large sizes and valid everywhere-successful selectors violating the claimed tradeoff for every choice of positive constants. The constructed table is allowed to depend on the size, D and the asserted restrictions. The proof does not assume one particular selected challenge or witness.

**Consequence.** For each fixed 0<ε<2, a Boolean fan-in-two circuit producing valid failures on all tables with N≤m^(2−ε) needs depth at least

    min(ε/2,1/2) log₂ m − O(log log m).

Indeed the cone of a depth-h output depends on at most 2^h input bits. A sharper reading is that either 2^h>√m/log^C m or 2^h>√c m/√N. There is no size or uniformity restriction on the circuit. A constant-locality map must sometimes return a formula of length Ω(m²). This is a lower bound for an input-indexed relation, distinct from a proof system whose range is a language. It leaves open even the possibility of a constant selector at a much longer horizon.

## Proof overview

Assume the contrary. Build a subcube of valid q-state programs with a short-input routine and a long-input routine, each having its own area of variable destination bits. All completions are valid programs. On short inputs we arrange a completion that preserves the entire response. For long inputs the selector might change nearly every formula bit. We preserve only the positions at which an assignment must be correct. The unary syntax and a minimum over a finite family are essential.

Write w=⌊log₂ q⌋, h=⌊w/4⌋, H=⌊√m⌋. The fixed prefix trie through h of [PI-1](probe.md) takes o(q) states and at most 2n+3 transitions. On a longer word scan up to H+1 to dispatch, then rewind. This uses O(H)=o(q) states and O(n) time. All large-size statements are uniform over the permitted D. We describe state allocations below.

### Short inputs, fixed dependencies

Reserve Θ(q) blocks, each with a pointer field of O(w) bits and at least w payload bits. The first block is indicated by a separate root field. Each payload or pointer bit occupies its own designated destination coordinate. The entire union of dependencies of the first 3H+1 bits of R touches at most (3H+1)D=o(q) blocks. If N<H simply take the first 3N+1 positions, since later padded bits are identically zero. Choose a list of ⌈H/w⌉+1 untouched blocks and set the root to its first address **before** evaluating any output. Fix the remaining short area initially at zero, leaving all long data free. The chosen blocks may be linked now or later. No dependency is assumed absent on the root.

If any setting of the long area gives a response of length n≤H in its formula, the trie excludes n≤h. Store that response's assignment in the chosen blocks along with the links. Do not change the root. The entire padded answer, including formula, is preserved because no queried coordinate was altered. The actual maximum index M is determined by F. Reading ⌈M/w⌉ blocks and emitting M bits takes O(n log(n+2)+w) steps including header processing, since w≤4n on this path. Thus the modified program succeeds on the selected challenge. If this case is absent, keep the original fixed values of the short area throughout.

### Short inputs, adaptive bit trees

Use instead the [PI-1 zero-origin dictionary](probe.md) on a constant fraction of the states. Start with every designated short word zero. If some long-area setting gives n≤H, follow the actual paths computing the first 3n+1 padded response bits (or through 3N+1 when smaller). They fix at most (3n+1)D coordinates. Agreement on this prefix forces the same F and assignment since the unary delimiter and the maximum variable index determine its full length. Since n>h, taking b sufficiently small gives (3n+1)D below the PI-1 constant times min(m,n²). The completion of PI-1 writes the chosen answer while respecting those short-coordinate pins. The time bound is K((3n+1)D+√n+n log(n+2)+w), plus linear scanning. The constant depends only on the reduced state allocation. Shrink b to fit the inclusive deadline. The long data never change on this completion. If no such short answer exists, keep every short word zero.

### The long-input stabilization lemma

All remaining completions now have n>H. Choose the **least** n realized on this subcube. Among responses with that length, choose a lexicographically least descending, zero-padded list of **all occurrences** of indices ≥t=⌈√n⌉, with repetitions. Call this the baseline. We use a minimum of a nonempty finite set. No efficient minimization is asserted.

Keep the following output bits equal to their baseline values by fixing a union of input coordinates. For an adaptive bit use the path on the baseline. The depth bound is per bit and all these paths are consistent.

1. Protect the zero delimiter at position n+1. Every remaining completion has length at least n by minimality. A longer pair prefix would put a one at n+1. So n stays exact. Merely keeping the last one and first zero without the minimum would be insufficient.
2. Within F, each named variable is a maximal run of the token 100. For every run of length ≥t protect the immediately preceding and following tokens, each a non-100 token. Protect enough additional non-100 tokens outside those interiors that no interval outside the guarded long runs can acquire a run of length ≥t. This costs O(n/t+1) tokens.
3. In the assignment keep every bit at positions 1 through t, **including currently unnamed indices**, and every bit at a baseline long index. If necessary use padded zero values. These positions are fixed now that n is fixed.

For the count in step 2, consider a gap between long runs, with its ends guarded or treated as virtual boundary tokens. While the next guarded endpoint is more than t token steps away, guard the last non-100 token within the next t steps. One exists because there was no long run in the gap. Two consecutive advances together exceed t since the first stop was the last available in its window. Thus a gap of length l costs at most 2l/t+O(1) guards. There are O(n/t+1) gaps. Each protected token needs three bits.

Validity of every selected pair holds by hypothesis. No long run can form in a guarded gap. Each protected long interval can only stay intact or split into strictly shorter runs. If any split, consider the largest original length which split. Its multiplicity drops, larger lengths stay unchanged and no other interval supplies the lost occurrence. This decreases the sorted list, a contradiction. The entire multiset of long runs therefore survives. There is no need to protect every unary stroke or prevent changes to short variable names, signs, or clause structure.

Let U be all indices through t together with the distinct protected long indices. Define a string through max U by retaining the baseline assignment on U and using zero elsewhere. Its ones have index sum at most t(t+1)/2+n/3=O(n). The gap argument of PI-1 encodes it in at most C₀t bits for an absolute C₀. For every remaining completion this string **truncated to the new maximum M** satisfies the new formula. Indeed every index that actually occurs is in U, and its answer bit agrees with that of the newly selected valid pair. In particular a new short variable cannot expose an unprotected value. There are at most C₁Dt fixed long-area input bits. This lemma is the step that replaces a bound proportional to nD by one proportional to √n D.

### Installing the string despite arbitrary fixed values

We give the full argument because a zero-origin dictionary alone cannot be used at this stage. Bits fixed above can have either value. Use ℓ=2w+4, p=⌈C₀t/ℓ⌉, and l=C₂Dp, with a sufficiently large fixed integer C₂. Set S=64ℓl. Uniformly for n>H, S=Θ(Dt). Since n≤c(m/D)², decreasing c ensures S fits a reserved Θ(m)-bit area. Also l<2^ℓ. Pointer and long data occupy disjoint banks.

Use the field with 2^ℓ elements, represented by a binary polynomial basis. Evaluate a polynomial with p field coefficients at l distinct field points, indexed by the binary expansions of 0,…,l−1. Apply a fixed binary linear injection from ℓ bits to 64ℓ bits of minimum nonzero weight ≥16ℓ separately to each value. Such a map exists by choosing a random binary matrix. For each nonzero input, the probability of weight below 16ℓ is at most (2·3^(1/4)/3)^(64ℓ) by the moment of 3^(−weight). A union bound over 2^ℓ inputs is below one. The existence of the finite field also follows from the distinct roots of X^(2^ℓ)−X in the algebraic closure, closed under the field operations.

Write G for the resulting S by pℓ binary generator matrix. Every nonzero input has at least l−p+1 nonzero evaluations by the polynomial root bound. Hence its binary image has weight at least S/8. Choose C₂ so C₁Dt<S/8. The program reads a data vector u of length S and uses **Gᵀu** as the gap stream. With fewer than S/8 coordinates of u fixed arbitrarily, every desired value can still be realized. Otherwise a nonzero linear functional annihilates the image of the free coordinates, making some nonzero Gv supported entirely on the fixed coordinates. This contradicts the weight bound. The program need never find the setting of the remaining bits. This is an existential completion of a table, and we can choose the desired stream followed by zeros.

### Native resource check

A fixed number of complete binary address trees of depth w−c₃ fit in a small fraction of q states for a sufficiently large fixed c₃. A leaf has a destination in an aligned interval of 2^d dictionary entry states, d=⌊w/3⌋. Its low d bits are independent data. The suffix dictionary writes the corresponding d bits on a work tape, then returns to a fixed exit. Use only one designated scan triple per leaf, by holding the input at the left sentinel and leaving the counter head at a blank separator and the receiving head at a blank cell. Other rows are fixed legally. Fixed-stride blocks of a constant number of words hold a pointer and w data bits. Put the root at a fixed address. This arrangement, including a constant number of return modes, uses O(2^(w−c₃)+2^d) states and Θ(m) independent bits. The constants and the area fraction are chosen before c. The short and long routines can use separate trees. States in the aligned intervals are excluded from all other allocations. All remaining states can be padded by legal reject rows.

For the short list the first tape holds addresses, a word offset and counters on fixed tracks. The second receives a block and is rewound for extracting the link and emitting the payload. Each block uses a constant number of lookups and O(w) steps in total with a fixed number of sweeps. There is no multiplication of a dictionary by the number of return addresses. Input length and maximum index can be found by unary walks and binary counters in O(n log(n+2)) on either path. The trie is unchanged for the very shortest inputs.

For the long path the polynomial basis data and the inner binary matrix require poly(w) fixed bits, installable by chains in poly(w) states. For instance store all ℓ² basis products, each of ℓ bits. No field-size register is placed in finite control. Counters for n,p,l and the stream length have O(w) bits because n≤c m² on the cases used. Oversized inputs may reject. For each output coefficient bit iterate through the l groups. Fetch a group in a constant number of word reads, form the corresponding column block of G by ordinary powering, field and binary matrix operations, and accumulate the bit by parity. All temporary operands, addresses and fixed parameters occupy poly(w) adjacent cells and all per-group operations take poly(w) steps by elementary binary sweeps. For example use the first tape for this scratch with the current address at its edge, and keep the second tape at the end of the accumulating stream with a blank temporary receiving region to its right. Erase this region after each group. An additional pass over the retained stream per output bit would cost only O(t²). Truncate the decoded output to M via a counter beside the gap counter, with the second head scanning the stream.

The total time on the specified long inputs is bounded by

    O(n log(n+2) + D n poly(w)) = o(n²)

uniformly for n>H and D≤√m/log^C m, where C is chosen larger than the fixed degree in the preceding time estimate plus two. The adaptive range D≤b log m is also covered. The compiler need not compute C. All code and field choices are nonuniform existence choices at size q. The controller executes every lookup and arithmetic operation itself. The physical alphabet and two work tapes are unchanged.

## Status and reproduction

The contradiction is that after completion the newly returned pair is required to witness failure on a formula on which the stored output is accepted. All modifications preserve validity and the state count. This excludes these selector classes even with arbitrary preprocessing and bit functions of unrestricted complexity, subject to the explicit locality condition. It provides no proof about arbitrary FP functions and longer challenges. A fixed pair with bounded dependencies can still have many possible outputs when the entire input varies. PI-14 does not assume a small menu of output formulas.

See [finite checks](../experiments/locality.py) and the source comparisons in the literature review. Standard concatenation is background. The use here is surjectivity under coordinate fixing. No decoding of corrupted words is involved.

