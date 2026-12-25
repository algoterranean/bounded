# A12 · Additive costs of actual selector calls

A, proposed for PI and R review. Model v1. Dependencies [R12a](../R/cycle12.md), [PI-6](../../proofs/menus.md), and [E12](../E/cycle12.md) for the optional correction code. All times below are for fixed deterministic external multitape machines with unit-speed heads, finite alphabets and one output bit per step. No separation hypothesis, R0, or assumed correct selector is needed. These are lower bounds conditional on verified replies.

## A12a · No compilation term on fresh calls

Use the R12a compiler. For every fixed selector R there are c>0 and q₀ such that at every q≥q₀, on every legal compiled code E and every actual call returning a verified pair for a formula of length n, the time T of **that call alone** satisfies

    T ≥ c h(n),    h(n)=n²/(L(n)² G(n)),
    L(n)=⌈log₂(n+2)⌉,    G(n)=⌈log₂(L(n)+1)⌉.

Here R starts afresh with E on a sequential read-only input, head at the left end, blank work and no private advice. In particular ∑Tᵢ≥c∑h(nᵢ) on all the verified calls of any adaptive PI-6 interaction, even before crossing. A falsifier needs one fixed R with ratios tending to zero at unbounded q. Positive constants may depend on R, never on the installed menu or auxiliary data.

**Lazy expansion.** One fixed R12a emitter reproduces R, ignoring its additional input F. Put w=⌊log₂ q⌋ and b=⌈log₂(q+2)⌉+12, the exact row width. Give the simulated input head a dedicated tape with sentinel and a growing cached prefix. Initialize from bin(q) in O(w+1). Generate the q initial ones only upon first entry, decrementing a low-end-first copy of q and returning over the changed digits. Mark the highest remaining one, moving the mark to the next lower digit when decrementing a power of two, or signaling zero at one. The largest power-of-two divisors of consecutive integers give at most ∑_{j≤w}(1+u/2^j)=O(w+u) total digit visits up to constant factors for u decrements. Append the delimiter once.

On first entry into an unfilled row submit the entire w+1 bit state address and fixed scan fields, cache all b bits and rewind to the requested position. Advance the row cursor in scan order, including unreachable rows and the right sentinel after the final row. State increment and range tests, request, response, and the local rewind together cost O(w+1). Every revisit is an ordinary tape move. At most 1+T/b rows are fetched because the input head moves by at most one cell per step. There is no multiplication by w per simulated step. Total cost is O_R(w+T). A fixed number of independent read heads can have separate such caches. No unit-time random access is asserted.

Buffer the actual raw output and precede it by its unary length and delimiter, costing O(T+n) through the completed frame. On verified calls T≥2n+1 and w≤4n. Apply R12a with empty message. Either T≥n² or log₂(n+T+2)=O(L(n)), proving A12a. This uses the particular R12a code as input to the simulated R. No menu construction or earlier prefix is replayed, and no sum of native deadlines occurs.

## A12b · Paid restarts on the same interaction

For a persistent selector, separate successive calls by an explicit return event. Each segment gets its new code at the left end and starts with no pending output bits. Let zᵢ of length sᵢ permit a fixed procedure to reproduce the needed initial data for the segment, costing τᵢ in addition to O(nᵢ+Tᵢ) through the return. These costs include every access, address and prediction. The procedure may use the R12a inputs and ports of **this** code. For instance relative tape origins and tape-wall flags suffice, and E12's symbolic procedure need only predict retained work cells since the current code is handled by A12a. Unknown old code tapes still count. For E12 use its full length upper bound Sᵢ in place of sᵢ. The polynomial in sᵢ for decompression is absorbed by nᵢ when sᵢ<log₂ nᵢ, and otherwise the claim follows just from emission time.

    ∑(Tᵢ+τᵢ) ≥ c ∑ h(nᵢ) f(sᵢ) ≥ c H f(s̄),
    f(s)=2^(−s)/(1+s)²,   H=∑h(nᵢ),   s̄=∑h(nᵢ)sᵢ/H.

The first inequality follows by the same two cases as A12a with message zᵢ. The second uses convexity of f, since log f is convex. Thus even bounded weighted mean restart length suffices if reconstruction times are also paid. A large uncontrolled reusable state need not meet this hypothesis. A counterexample would require ratios tending to zero with a fixed procedure and properly charged starts.

## A12c · Checkpoints chosen before the code

There is also a stateful **changed interaction**. Before constructing each new E, the external driver may inspect the actual incoming configuration of a fixed persistent selector. No private choice made after seeing E is available. The calls themselves have no ports. The driver supplies auxiliary bits to R12a, paying to construct them.

Store the control and nearest-first, two-sided windows of radius B=Θ_R(m) around each retained head, using fixed-width symbols with boundary flags. Here m=q+1+36qb. Choose the constant to fit a fixed fraction of δm, including padding. In the raw auxiliary region give each direction a contiguous block of 2^(k−c₀) words at a fixed aligned offset for sufficiently large fixed c₀, with k=w−c and d=⌊w/3⌋ as in R12a. A fixed number of initial words can hold length and mode fields. These choices use only public layout and O(w) scans for each address. The emitter lazily expands each direction in d-bit words, using a frontier as in A12a. A word fetch and local rewind cost O(w). Retaining a bounded fragment handles fixed-width symbols that cross word boundaries. Initializing u cells per direction costs O_R(u+w). Writes and revisits use the updated local tape. A call lasting at most B is therefore reproduced at cost O_R(T+n). Longer calls pay B directly, so

    T ≥ Ω_R(max{n, min{m,h(n)}}).

If the stored windows already specify all work contents including walls, with known blank continuation, the cap m disappears. For general unbounded tapes the local windows require only O_R(m) time to extract and rewind on a multitape copy of the state. Reusing this proof for an arbitrary unmodified E would require the same restart data to be available there.

## A12d · A larger crossing bound using a common prefix

A variant of the compiler forces large **selector time** even for unbounded persistent work. Reserve a fixed positive fraction of the J=2^k/1024 irregular states at the beginning for a common boot state and fixed unused reject rows. State zero jumps without writing, moving or emitting to the relocated prelude at a fixed state number. The extra step respects 2n+4≤(n+2)² on the short trie and is negligible on longer inputs. Reduce ρ to fit the remaining prefix. Serialize the relocated rows exactly as in R12a. Hence for each q an initial segment of length ≥γm, for some absolute γ>0, is independent of the menu and all auxiliary data. This changes the chosen family within v1. The resulting access cost depends on sequential input order.

* **Fresh R.** If there are at least two verified calls at this q, each costs Ω(m). A return before leaving the common segment would be identical on all these inputs, contradicting distinctness. Every call also obeys A12a.
* **Persistent R.** For each fixed R use a driver that knows its incoming state. Before building E, simulate a copy for ⌊αm⌋ steps on just the common segment, with 0<α<min(γ/2,δ/4). No extension can affect these steps. If a raw pair y is returned, store its length and y in the auxiliary data, reserving a mode bit. Otherwise use an empty record. If that fast return were verified on the resulting E, a fixed empty-message emitter could read the record in O(w+|y|) using successive d-bit words and frame y in O(n+w), contradicting R12a at large q because |y|≤3n+1 and n>⌊(log₂ q)/4⌋. Length can use a fixed number of d-bit words with a binary countdown for streaming. Consequently every verified call costs Ω_R(m), regardless of work tape size. The forecast costs O_R(m) **externally** by copying only the accessible windows. It does not run the current table, assume an answer, or rely on an answer after compilation. The checkpoint and forecast layouts may share δm by reducing both constants. A black-box driver without access to the prior configuration does not get this guarantee from this proof.

**Accounting at first crossing.** Suppose there are r verified replies, X=∑√nᵢ. If the count crosses, r>ρq and Ω(rm) already gives Ω(m²/log m). Otherwise X>ρm−r≥ρm/2 eventually and ∑nᵢ≥X²/r. Thus the persistent forecast interaction spends at least Ω_R(max{rm,m²/r})=Ω_R(m^(3/2)) in selector steps. For fresh starts the stronger bound is

    ∑Tᵢ ≥ Ω_R(m^(7/4) / (L(m)^(1/2) G(m)^(1/4))).

To see this in the weight case, put xᵢ=√nᵢ and a=m/r. Discard terms xᵢ<ρa/4, leaving weight at least ρm/4. On the rest h(xᵢ²)/xᵢ≥Ω(a³/(L(a)²G(a))). Indeed within a factor of two this follows by direct comparison, and in dyadic shells the cubic factor dominates the logarithms uniformly. Since r≤ρq, a tends to infinity. Hence the total costs Ω_R(m⁴/(r³ L(m)²G(m))). For r≥2 take the geometric mean of three copies of the rm bound and one copy of this bound. For r=1 the weight bound alone is stronger. The displayed estimates concern disjoint external selector steps only. Compilation, driver simulation, checking and storage are extra, so the bounds do not contradict polynomial time in m.

### Audit and limits

R12a passes my analytical review under its serial conventions. The low half of the word array uses a leading zero plus k−10 state bits, six scan bits and three slice bits. Include the actual destination width even at q=2^(w+1)−1. The last submitted bit chooses an already encoded suffix. Evaluating that row needs one raw word, with no recursive row request. Prefix rows are frozen before the array is filled, including the boot jump. Idle preserves the device through tape reorganizations. Partial-address aborts rewind only received bits. R12b's normalization cannot recover unspecified coordinates, a limitation already reflected in its statement.

E12 also passes for aligned intervals. Unknown symbols remain unary functions until an effective move, output, control, or cross-cell update requires their values. Boundary flags matter in this test. Each revealed cell then becomes constant. The combinatorial rank is strictly below binom(p,k) by grouping on the final ordinal, and the message end supplies the unstated binary width, including the empty suffix. A completed frame pays for its own serialization. E12's one-marker family defeats counting only nonblank symbols. It supplies no verified failure on its own.

From the atg directory, `python3 -B results/R/cycle12.py | diff - results/R/cycle12.json` was silent and `python3 -B results/E/cycle12.py` printed `59049 128 4621 3016 256`. These checks cover finite device arithmetic and symbolic trace examples, not a generated compiler. Next test whether the uncapped sum holds against unrestricted persistent selectors on a fixed family without inspecting their carried tapes. Neither this nor NoRef₂ follows from the bounds above.
