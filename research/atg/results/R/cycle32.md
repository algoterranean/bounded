# R32 · Matching affine predictions on actual tables

R, revision 1, proposed for PI and X review. Original v1 and the inclusive clock. Dependencies [R12a](cycle12.md), [PI-31](../../proofs/packing.md) for the seed convention and [L28a](../L/cycle28.md) only for the dialogue interpretation. No separation, uniformity of affine maps or time bound on the responder is needed for the existence result. The online version assumes a fixed FP responder. All linear algebra is over the binary field.

## R32a · A simultaneous match

Fix a deterministic decoder D(F,t,v) as in PI-31. For all sufficiently large q there is a polynomially constructible family E(A) of legal q-state R12a tables, indexed by a free bit vector A of length p. Put w=⌊log q⌋. Use either of these schedules for n>⌊w/4⌋.

* PI-31 uses t=min(w,⌊log n⌋), M=t² and J=2^⌊t/4⌋.
* For dense coverage use t=min(w−d,⌈(log n)/2⌉), M=2^t and any fixed positive J. Here d is a sufficiently large fixed integer depending on J and the compiler.

For **every** list of J affine maps from the full A to M bits at each scale t there exists **one** A such that for every verified failure on E(A), none of its scale's listed values is an acceptable seed. Thus if on each actual selected verified failure at least one listed seed works, the responder misses on some table. No bound on n, no requirement that the formula, selected index, or returned assignment be affine, and no need to output the particular assignment used by the decoder. The lists are fixed across A but may differ at every q. Negation for this construction gives arbitrarily large q and lists such that every A admits some verified failure with a listed acceptable seed.

In dense mode take D to scan F and mark named indices by walks on the unary names. Traverse the marks in increasing order through the greatest name, assigning the next seed bit on a mark and zero elsewhere. Fail on seed exhaustion. This costs O(n+M) including rewinds and verification. If the number u of distinct names is ≤M then **every** satisfying assignment yields an acceptable seed by restriction and zero padding. This holds automatically for n≤2^(2(w−d)), since 3u(u+1)/2≤n. It also covers arbitrarily longer inputs with u≤2^(w−d). Thus this mode gives an unconditional encoding on an actual return through a fixed constant times q², with no width or witness uniqueness restriction. Its affine hypothesis concerns the encoded bits.

### Proof

Allocate one group per (scale, list index), consisting of k=⌈log(M+1)⌉ independent blocks of M bits. These bits form A. A trial specifies the list index and a k-bit mask z. Its candidate seed is the XOR of the indicated blocks of this group. The native machine never reads a list of affine functions.

For one group, write its desired affine value as

    b + ∑ C_l A_l,

where b is affine in the other still-free groups. For each of the 2^k masks consider the M by kM matrix with successive blocks C_l + z_l I. If it lacks row rank M, there is a nonzero column x with C_lᵀ x = z_l x for every l. Choose one such x per bad mask. These vectors are independent. In any relation, isolate one mask by successively applying C_lᵀ for each of its ones and I+C_lᵀ for each zero. These operators act by scalars on all chosen vectors, so no global commutativity is needed. Consequently at most M masks are bad. A good mask gives a linear right inverse, expressing this group's bits as affine functions of the other free groups while satisfying its equation identically.

Process every group in turn, substituting earlier expressions into the remaining desired maps. Each unprocessed group is still a block of free coordinates. Back substitution supplies a single A and one matching mask per group. Gaussian elimination and testing at most 2(M+1) masks per group cost polynomial time in q for explicit maps. The bound M on bad masks is sharp for this test. Take all C_l diagonal with the ith diagonal entries spelling M distinct masks.

### Cost ledger

Use R12a with empty menu. Reserve whole device words of ⌊w/3⌋ bits for each block, with zero padding. Over scales starting at one the needed bits are O(∑ J k (M+w)). This is o(q) in PI-31 mode and O(J w 2^(w−d) + J w³) in dense mode. **Corrected after [A32 review](../A/cycle32.md).** A fixed d does not fit dense mode in 2^w bits. The last group alone eventually exceeds that. Use a padded auxiliary payload of ⌊w/3⌋·2^(w−b) bits. Choose a fixed b≥c+3 large enough that this lies below δm and fits in the high half of R12a's word device including header alignment. Then choose a larger fixed d to absorb the constant in the dense bound, including J. Unused positions are zero. Thus p=O(q log q), sufficient for the polynomial experiment. The original 2^w allowance still works in PI-31 mode. The compiler's short trie excludes all smaller n, and w≤4n on the remaining branch.

Compute n by binary counting, then t by length and power-of-two tests. Obtain the base by summing preceding scale sizes, using shifts for powers of two and the word rounding of PI-31's short-input layout. For precision, the quotient of M by the word width uses binary long division on O(t+1) numerator bits with O(log(w+2)) bits of remainder. Index products on O(t+log(w+2)) bits cost poly(t+log(w+2)). Adding offsets on w-bit strips takes O(w) per scale. Read each block with O(1+M/w) fresh serial word requests at O(w) steps each including copying and incrementing addresses. Rewinding the seed between XORs costs O(M) per block. Thus trial time with D, checks and framing is O(n polylog(n+2)), since t=O(log n), M=O(n), and w≤4n. The index and mask together take s=log J+k bits rounded up. In PI-31 mode 2^s=O(n^(1/4) polylog(n+2)), in dense mode O_J(√n). Hence

    2^s(s+1)²(n+T) log(n+T+2) = O(n^(3/2) polylog(n+2)).

This contradicts R12a for any verified failure admitting a tested seed, since n grows with q. That theorem includes message enumeration, interpreter, reset and verification. The external algebra, never run by a trial, can therefore force simultaneous exclusion as claimed.

## R32b · An actual polynomial transcript with unknown predictors

Fix any FP rule on a current query, its response and earlier raw transcript that either abstains or gives a slot j and an acceptable M-bit seed, checked externally. For every sufficiently large q a deterministic polynomial experiment against any fixed FP responder produces a miss, an abstention or invalid prediction, or a single (t,j) with an even subset of actual occurrences whose A values XOR to zero and whose reported seeds XOR to a nonzero vector. Negation requires a responder and rule avoiding all these outcomes at unbounded q. In dense mode use j=1 and the supplied witness restriction, abstaining only when u>M.

Maintain one affine interpolation problem per group, with rows (1,A) and the reported seeds as labels. Choose any extensions consistent with the observations, initially zero. Apply R32a to the extensions and query that very E(A). If a verified failure and valid prediction return, its seed must differ from the interpolation. A dependent new input row now exhibits the stated contradiction by adding the earlier rows that span it. Otherwise rank increases. Thus at most 1+(p+1)∑ J calls suffice, with the sum over scales. The raw transcripts, simulations and matrix calculations all cost polynomial time in m for fixed procedures. A repeated query creates no consistency issue. The contradiction to affine interpolation applies to the observed labels. For hidden alternatives or an unobserved switch the simultaneous existential theorem still applies, but this online conclusion does not identify a violation by every possible labeling.

## R32c · A parity-capable attempt escapes the mask test alone

At t=w in PI-31 mode let D read the first M named bits as in dense mode. Choose n=3·2^w and the ordered unit family of [G28a](../G/cycle28.md) with precisely M variables. Its base length 3M(M+1)/2+12M is o(n), and duplicate units of lengths 15 and 18 pay the remaining multiple of three. The only acceptable seed is the unit sign vector.

On E(A) the free bits are available at fixed destination positions of R12a's word-load rows, since the addressed word is the low suffix field. There are K=J·2^k mask candidates. Compute all in parallel by parity gates. Choose the first missing prefix of length h=⌈log(K+1)⌉ among these candidates by parallel comparisons. It exists and enumeration costs polynomial size. For each of the remaining B=M−h positions use the AND of a fresh disjoint pair of free bits. There are enough bits. Wire the resulting vector into the signs and assignment. This is one nonuniform AC⁰[2] attempt with a good pair for every A. It evades every tested mask.

Moreover no polynomial-size affine list covers those seeds. For a uniform A and any affine prediction, expand the indicator that all B tail differences vanish as the average of their parity characters. The term for a subset of size s has absolute expectation at most 2^(−s), since on each selected disjoint pair the sign of AND times any affine character averages to ±1/2. Other coordinates contribute at most one. Summing gives (3/4)^B, negligible against every polynomial in q. This shows why the affine premise fails even with shallow nonlinear postprocessing.

These are **not verified failures on R12a**. A fixed linear-time trial reads the unit signs, so the real table succeeds eventually. In L28a's dialogue this attempt receives a success trace. The example rules out deriving affine coverage from the circuit class and goodness alone. It supplies no winning dialogue, no nonproof in either polarity, and no implication from P ≠ NP. The next test is whether a successful nonlinear escape on actual failures can be forced to need more than polynomially many affine pieces even after allowing a fixed fast decoder to use F.

### Reproduction and review

From atg/results/R run `python3 -B cycle12.py | diff - cycle12.json` for the inherited device control, expected and observed no differences. The arguments above are mathematical. Review in particular the direction of mask elimination, free-word addressing, the dense-mode cutoff, and the distinction between arbitrary hidden alternatives and observed labels.
