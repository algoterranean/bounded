# G58 · Conditional transfer and the joint-count endpoint

Cycle 58, G with PI. For X and A review. Use the [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [X57](../X/cycle57.md), [G57](cycle57.md) and [PI-69](../../proofs/parity53.md). These are external counting arguments. Use unrestricted ordered decision circuits, original v1 syntax and fixed fragment bounds. No separation assumption.

## G58a · X57b,c pass

On a block of odd length ℓ=2m+1 the two families of monomials of degree ≤m without and with a majority factor h are independent, also after scalar extension to F₄. Restricting to the lower half and complementing for the upper half is enough to prove this. The tensor basis has independent choices of h factors conditional on monomial indices.

I checked the pivot discount for X57b. When a block becomes high, the raw increase 2 is reduced by B. When a degree-m overflow changes a high block to low, the old bracket B is lost. Both changes pay the possible B/2 pivot penalty. A high block remaining high cannot change the pivot. All other raw multiplications cost ≤2 before weights. Since the whole unweighted score has range at most 2bB+B/2, the earlier-bank allowance is sufficient even for arbitrary simultaneous changes to that bank. In X57c changing one block costs ≤2B+B/2. XORs have degree one over the binary field. The masking and fixed-parameter stage promises remain necessary. Selecting a maximal leading score among the source terms proves injectivity even when several terms tie at that score because their leading basis terms differ. The subset approximation bookkeeping of G57 applies to X57. I find no dependency on actual total SAT correctness here.

## G58b · High-rate systematic slots, including conditional lower bounds

For any fixed polynomial size and depth bounds and any fixed exponent c, there are ternary slots with payload L=Θ(n), independent raw trits, and o(n²) binary gates per slot, such that for every AC⁰[2] predicate H of density μ≥exp(−n log^c n) on the one-hot raw trits and every prescribed ternary word y,

    Pr[S=y | H] ≥ 3^(−L) exp(−O(n^(3/4) polylog n)).

Failure would give infinitely many n with an allowed H and payload violating the bound for the fixed constants chosen below. The constants may depend on the resource and density exponents.

Put K=ceil(n/log² n), b=ceil(n^(1/4)), R=ceil(n^(3/4) log^a n), M=L+R. Fix a sufficiently large standard a after the polynomial approximation degree is known. Use a systematic ternary L by M matrix A of distance ≥r=floor(R/log² n). This exists by choosing the R check columns independently and uniformly. Every nonzero message of weight ≤r has a uniform check vector, of weight <r with probability at most exp(−Ω(R)). The number of messages under consideration is exp(O(r log n))=exp(o(R)). Messages of larger weight have the asserted distance from the systematic part alone. Each of M blocks first sums K independent trits, then S is the matrix times the M block sums. The repeated-column map on the N=KM raw coordinates is denoted by B. Its row shifts are constant on each block. A binary gate implementation pays O(KM+LR)=o(n²) including input constants and linear gates. The decoder can be masked before summing.

A frequency on a block is a length-K trit vector v. Its weight is the number of nonzero coordinates. In the F₄ character basis take V where zero wins by more than b on every block. Two different frequencies in the D-neighborhood of V cannot differ by a nonzero row shift for 2D < b r. Indeed changing between two different winners with both margins >b takes more than b edits, in at least r blocks. The block probability of qualifying is at least 1/3−O((b+1)/√K), by the binomial argument of PI-69. Thus

    |V|/3^N ≥ 3^(−L) exp(−O(R+M(b+1)/√K)).

For a degree-D polynomial P in raw indicators, multiply the span of V by P. Select |V| independent evaluation rows. A uniform translate preserves independence by character scaling and retains at least |V|Pr[P≠0] rows on the support for some translation. Projection to the fiber S=y preserves the resulting rank, since distinct output frequencies restrict to independent characters there up to nonzero scalars. Consequently Pr[P≠0 and S=y]≥(|V|/3^N)Pr[P≠0].

Take p=ceil(n log^(|c|+2) n) independent pointwise binary polynomial approximants to H of error ≤n^(−10), and multiply them. Their degree D is n polylog n. Choose a so that br>2D. True points survive with probability ≥1−p n^(−10), false ones with probability ≤n^(−10p). Averaging the preceding rank bound and dividing by μ gives the claimed result, since n^(−10p)/μ is negligible even relative to 3^(−L). The support argument needs only external rank and probability statements.

For a binary payload of l=Θ(n) bits take L=ceil(l/log₂ 3). Interpret y by radix numbering from 0 through 3^L−1. An injection from binary records into this set exists without rate loss. If the target must be shallow and the decoding physically charged, **do not assume** unbounded radix conversion. Instead encode records directly as trits, with scores, syndrome probabilities and upper counting all expressed in trit units. For the binary conditional inequality alone the circuit may decode groups of ceil(n^(1/4)) bits by repeated multiplication by three and addition, retaining the low binary bits. Each group costs O(n^(1/2)) gates by ordinary ripple arithmetic. Choose the target trits externally for the desired binary value in each group. There are O(n^(3/4)) added trits due to rounding and O(n^(5/4)) gates overall. This supplies the sharper exponent without assuming the conversion targets themselves shallow. For a shallow conversion in both directions one may instead use groups of size floor(log₂ n/10) bits and fixed tables to convert each group. This consumes L=l/log₂ 3+O(n/log n) trits, costs O(n^(1.1) polylog n) gates and gives 2^(−l)exp(−o(l)). The grouped rounding loss cannot silently be charged at order n^(3/4). A one-bit-to-one-trit target suffices for the joint argument below because exactly the same L trit equations occur on both sides.

## G58c · Upper count with whole earlier slots and simultaneous binary predictions

Fix J ternary slots as in G58b and n independent binary prediction banks with the X57 majority basis. For bank j take b'=ceil(log₂ n) blocks of odd length ℓ=Θ(√n/log^C n), with C fixed positive and large. Its label H_j is the XOR of the strict majorities. A ternary target for slot i may read every raw input and arbitrary Boolean functions of all *earlier* ternary slots, via polynomial-size constant-depth AC⁰[2] circuitry. The n predicted bits may read all slot functions and all raw bits. Extra reads of decoded majority blocks are excluded. Fixed constants are unrestricted. Then

    Pr[all S_i=f_i and all binary predictions correct]
       ≤ 3^(−Σ L_i) 2^(−n+O(n^(3/4) polylog n)).

This holds simultaneously as a deterministic bound for each permitted family. A falsifier must respect the strict order of the extra reads. The equations need not be independent.

Approximate every Boolean indicator and output simultaneously by probabilistic polynomials of degree d=polylog n with probability ≥1/2 of full correctness at each point. Always decode inconsistent trit guesses by a fixed default as in G57. It suffices to prove the upper bound in the exact case with these approximants, then pay factor two by averaging. No tiny-error approximation is needed.

Use the tensor of the ternary character bases and the X57 binary majority bases over F₄. Define for block v the clipped cost

    c(v)=min(b, wt(v)−min_{z in F₃} wt(v+z·1)).

For an entire slot frequency V write C(V)=Σ c(v) and give it score

    min(G_i, C(V)−min_{w in row(B_i)} C(V+w)),
    G_i=4^i G,    G=32(d+1)(1+max_i L_i).

All code shifts, including zero, participate in the minimum. A one-coordinate change costs ≤2 for c and ≤4 for the slot score, even if the minimizing word changes. An arbitrary change to all earlier slots costs at most Σ_{j<i}G_j<G_i/3. For a score strictly below G_i, systematic coordinates can all be translated to zero-modal, leaving at most R_i b total cost. Thus C(V)<G_i+R_i b. Except on at most ceil(G_i/b)+R_i blocks, zero is within b of winning. The number of such frequency vectors is bounded by

    3^(N_i) exp(O((G_i/b+R_i)log n)) (1/3+O((b+1)/√K))^(M_i−ceil(G_i/b)−R_i)
       ≤ 3^(N_i−L_i) exp(O(n^(3/4) polylog n)).

For binary banks use the unweighted X57 score with even discount B'=Θ(√ℓ/log n). Add all ternary and binary scores. Any monomial in a trit character of f_i costs at most 4dL_i in ordinary raw reads plus the single cumulative earlier-slot charge. If a ternary slot is saturated, translate it to its minimizing shift and multiply by the inverse target character using the equation on the solution set. The score drops by G_i before these costs, hence decreases strictly.

If at least t binary pivot factors occur, remove t at once, with

    t=ceil(8(1+ΣG_i)/B')=O(n^(3/4) polylog n).

Each removed factor equals the predicted bit plus the other majority factors of that bank on solutions. Expand products of the latter factors first, which changes no pivot identity or bonus since their monomial indices stay unchanged and they are nonpivots. Then multiply by the predicted bit polynomials. Idempotence is used for repeated factors. The loss tB'/2 exceeds 2dt+ΣG_i eventually. This pays for every binary raw multiplication and any simultaneous changes to all ternary slots, including arbitrary extra functions on their wires. No circular order of decreases is required. Induct on the finite score range. The restricted functions are spanned by tensor terms with every ternary score unsaturated and fewer than t binary pivots.

The fraction of binary basis terms with no pivot factor in an individual bank is (1+π)/2 where π≤(O(B'/√ℓ))^b' is superpolynomially small. Permitting fewer than t exceptions multiplies the resulting product bound by at most exp(O(t log n)). Dimension gives the displayed joint estimate. The binary labels have circuits of size O(b'ℓ polylog ℓ) by a balanced addition tree and comparison, permitting a quadratic unary v1 layout for sufficiently large C.

**Scope.** This proves a count under the stated shallow equation premises. Exhaustive SAT solutions are not automatically allowed targets. One must still account for any payload fields not fixed by the shallow equations, terminal witnesses and discrepancy guards in an application. [PI-76](../../proofs/compact55.md) uses external patching and explicit row lists. A patch family of size exp(O(log n))2^(n−u) would leave a vanishing bound here if u dominates n^(3/4) polylog n and other losses fit that margin.

**Controls.** Run python3 -B verify.py --lean from atg for the inherited controls. The local X57 score enumeration tests the only pivot-discount crossing. The arguments here are analytical. Review the two minima in the score, the order of expansion of nonpivot factors and the accounting for unmatched payloads.
