# G1473 — Actual equational diagram label tensors: precise tensor-power and adelic obstruction

This is a direct test of the ATA mapped-residual route in ROOT1471 II on the ordinary selector/Skolem/Q ground equations of L1469, not a new SAT encoding or assumed family of negative certificates. We construct shared placed labels and operation maps from real candidate structures, compute their exact geometric and local p-power behavior, and identify why the natural tensorized residual does not furnish the required strict uniform budget. The obstruction is limited to these synchronized label constructions; it does not refute the general ATA program.

## 1. Real term values, shared placed labels, and actual operation maps

Fix a finite ground E diagram Δ and a finite nonempty catalogue Ω of r actual standard candidate structures. Each has an actual legal native code and degree parameter (or an arbitrary standard parameter if simply evaluating E), all ordinary FP functions interpreted with their actual standard values, and a fixed total standard Skolem reply function s_ω. To build the catalogue from E1470's bounded real-record lane, choose actual physical histories, actual separate witness proposals, and coherent partial reply function values on **complete** (F,w) arguments; extend these finite assignments arbitrarily to a total standard function. Actual Q may fail, as the aim is to find a satisfying candidate, not presume one. No formula-only witness caching: two distinct complete pairs may have different separate YES witnesses. Terms are evaluated recursively using the one s_ω for each candidate. In every such standard expansion the old axioms and selector/mixing equations hold (even for arbitrary s_ω, since a Boolean selector in the standard structure chooses one of two actual inputs). Only the new c_Q=1 instances may fail. We evaluate the actual characteristic of original Q, not merely a physical YES bit.

For every actual ground node t let z_t(ω) be its actual standard value. Use a common finite label alphabet consisting of all pairs (ω,z) needed for values in the finite diagram (extend to a finite closed table on the finitely many supplied f-tuples, arbitrary default on unspecified tuples). At two sites a,a' distance one, define the unweighted integral diagonal placed tensor

    V_t = Σ_{ω∈Ω} e_(ω,z_t(ω)) ⊗ e_(ω,z_t(ω)).

The constant labels use actual 0 and1, so at each nonempty candidate they differ. Each V_t has rank r over every field. Let X=V_1−V_0. Its 2r nonzero diagonal coefficients are ±1, and the two-site Euclidean geometric value H(X)=log(2r) (two-site flat rule). The archimedean coefficient budget log||X||₁=log(2r). There are no identity multiplicity weights or artificial coefficient inflation; the candidate coordinate is a genuine common synchronization label recording which actual structure supplied the ground term values.

There is a single shared local map for every function f of arity k. On elementary basis tuples with all k candidate coordinates equal to ω, send them to e_(ω,f_ω(z1,...,zk)); on unequal candidate coordinates send to zero. Use the same map at each of the two sites, with finite defaults on tuples not needed. Thus

    V_{f(t1,...,tk)} = (L_f ⊗ L_f)(V_{t1} ⊗ ... ⊗ V_{tk})

exactly on every actual application in Δ. Coefficients of L_f are 0/1. For f=s, f_ω is the actual coherent reply function on supplied pairs; for old f, actual standard operation. The operator depends on the finite candidate catalogue and observed table; we are not claiming that a general finite table can be reconstructed efficiently from the syntax of Δ alone. The same maps preserve selector operations, Boolean gates and c_Q computations on these actual labels, including mixing; each occurrence uses the same f-map. This is a genuine shared placed map, not independently chosen output tensors that violate congruence.

The local maps tensorize exactly: after the fixed permutation grouping corresponding copies, use L_f^⊗N on each site, giving labels T_{t,N}=V_t^⊗N and exact application equations. Their coefficients remain integral 0/1, with no p-adic denominator loss. Literal equality residuals are therefore the only defects of these actual standard candidate labels. A hypothetical proof of 0=1 would yield the standard finite proof-path telescoping relation among these **true powered** defects. The key issue is the value of the endpoint, next section.

## 2. Genuine arithmetic obstruction: a true powered difference is not the power of the difference

For t,u let q_{t,u} be the number of candidates whose actual term values are equal. The support of V_t contains r diagonal positions, that of V_u contains r, and their intersection has q. At power N, their support intersection has q^N positions. Therefore the actual label difference has exactly

    rank(T_{t,N}−T_{u,N}) = 2(r^N−q_{t,u}^N)

over Q and every residue field. Its nonzero entries are ±1, so for every prime p and precision b≥1 the least rational rank within p^b congruence (among integral/local-integral matrices) equals this same number. Lower bound is immediate by reduction mod p, upper bound by using the matrix itself. This remains true regardless of the actual Q truth or Skolem dependence. If q<r its per-copy geometric value tends to log r, independent of the fraction of failing candidates; if q=r the difference is zero. Thus a small nonempty base mismatch does NOT become an exponentially small actual powered mismatch.

For constants q_{1,0}=0. Their actual difference is

    T_{1,N}−T_{0,N}=V_1^⊗N−V_0^⊗N,   rank 2r^N.

But ROOT1471's ATA criterion requires V_{1,N}−V_{0,N}=X^⊗N with X fixed. Our X=V_1−V_0 instead has

    rank(X^⊗N)=(2r)^N.

For N>1 the two matrices are unequal (e.g. mixed 0/1 patterns are absent from the actual true powered difference). Both reside in the same placed ambient tensor alphabets. The difference matters exponentially: using H(X)=log(2r) on the left and log r as the per-copy residual value would manufacture a **false log2 saving per copy**. It would violate the required endpoint hypothesis, not prove a new contradiction.

More quantitatively, any purported repair expressing X^⊗N modulo p^b as a sum of m_N integral matrices each of rational rank≤2r^N must satisfy

    (2r)^N <= rank_Fp(Σ_j Y_j mod p) <= Σ_j rank_Q(Y_j) <= m_N·2r^N,

because all nonzero diagonal entries of X^⊗N are units. Hence m_N≥2^{N−1}, at every prime and positive precision. This is sharp up to factor two using the elementary multilinear expansion of (V_1−V_0)^⊗N into 2^N mixed terms, each of rank r^N. In a sum-law estimate for a flat, log m_N contributes at least N log2−O(1), exactly restoring the apparent missing geometric allowance. It cannot be swallowed by the fixed finite proof-size term O(log M_P) in ROOT1471's criterion. This is a uniform quantitative obstruction even to congruent approximants at arbitrary precision, not just an algebraic identity warning. If arbitrary proof-path maps instead increase residual ranks, that is a failure of the assumed mapped-residual low-geometry premise.

Centering each label at V_0 and then powering would force the desired endpoint: W_{t,N}=(V_t−V_0)^⊗N gives W_{0,N}=0 and W_{1,N}=X^⊗N. But the exact shared multilinear map above no longer acts on these centered powered labels; a multilinear map on zero input is zero, whereas e.g. the actual selector M(0,x,y)=y can be nonzero. At base, add-back V_0 yields affine multilinear formulas. On tensor powers those add-back terms contain every mixed-copy product (V_t−V_0) and V_0, with 2^N expansions. In general a new shared map allowing affine or polynomial operations might be constructed, but the natural exact synchronized maps do not supply the requisite fixed-size low-rank telescoping expansion; the rank bound above prevents repairing the endpoint while keeping those low-rank summands and subexponential count. We do not assert that every possible centered noncommutative tensor model is impossible.

## 3. Actual c_Q support identity and why ordinary source coherence does not fix amplification

Because every old axiom, Boolean/selector equality and Skolem mixing equation holds in each standard candidate expansion, the only possible defects are actual Q failures. On a Booleanized Q instance c_i=c_Q(a,b_i,s(b_i)), its equality defect V_1−V_{c_i} is X restricted to the actual failed-candidate subset (where c_i=0); it vanishes on candidates passing that instance. This uses E1470 genuine reply semantics; no fictitious truth values or independence of distinct witnesses. If every Ω candidate fails at least one required Q, partition Ω deterministically by first failed Q, giving subsets Ω_i and masked defects X_i. Then

    X=Σ_i X_i,  rank X_i=2|Ω_i|,
    X^⊗N=Σ_{i_1,...,i_N} X_{i_1}⊗...⊗X_{i_N}.

The subsets are disjoint and their base sizes sum r. For each power word the rank is 2^N Π |Ω_{i_j}|, and supports of distinct nonzero words are disjoint. Summing ranks over the actual power words gives exactly (2r)^N. Therefore this expansion saturates the geometry budget, rather than furnishing excess. A single base equation can fail on a small fraction of candidates, but a different one may fail on each other candidate; the N-fold power covers all coordinatewise failure patterns. The multiplicative reduction in support when requiring all copies to fail the same equation is NOT a consequence of the actual finite diagram. If the union of failed sets does not cover Ω, one genuine joint model witness is already present by simple support (ROOT1471 entropy theorem offers a noncircular way to prove this for restricted code distributions). Arithmetic powers do not substitute for a bound on actual joint failure coverage in this synchronized table scheme.

## 4. Nonunit weighted actual labels: exact normalized local/global budget and map losses

Suppose the candidate catalogue carries genuine positive integer multiplicities a_ω (e.g. counts of actual coherent record-choice data mapped to a fixed candidate structure) or other explicit positive weights. Use weighted labels

    V^a_t = Σ_ω a_ω e_(ω,z_t(ω)) ⊗ e_(ω,z_t(ω)),
    X_a=V^a_1−V^a_0.

Each a_ω is repeated twice in the signed diagonal of X_a. Same shared operation maps need a coefficient correction: on synchronized tuple ω, one local leg carries coefficient a_ω^{1−k}, to reduce the input product weight a_ω^k to the desired a_ω. Thus the exact weighted map has p-adic denominator valuations up to (k−1)max_ω v_p(a_ω); at N powers they scale by N. These losses must be included as in ROOT1471 local path accounting. Even before such losses there is an exact two-site global obstruction.

Write h̄=(1/r)Σ_ω log a_ω. At power N the rank R=(2r)^N, and the total valuation of its nonzero diagonal entries is N R (1/r)Σ_ω v_p(a_ω), by counting independent coordinates (weights repeated twice). For any integral approximation Y_{p,N}≡X_a^⊗N mod p^{b_{p,N}}, its rational rank is at least the number of diagonal entries of valuation <b (ROOT1439's unit minor proof). Thus if rank(Y_p)≤e^{Ns} with one fixed s<log(2r), the omitted fraction of entries is at least 1−e^{−Nδ}, δ=log(2r)−s>0. Every omitted entry at optimal precision consumes at least b total valuation. Summing over primes yields the exact dimension-uniform bound

    (1−e^{−Nδ}) Σ_p (b_{p,N}/N) log p <= Σ_p (1/r) Σ_ω v_p(a_ω) log p = h̄.

This uses the ordinary integer product formula, no unverified general spectral theorem. It allows different local approximants at every prime. The same conclusion holds with an o(N) geometric slack by replacing δ with any fixed smaller positive value eventually. Taking limsup gives total normalized local precision≤h̄. But

    log ||X_a||₁ = log(2Σ_ω a_ω) >= log(2r)+h̄

by AM-GM. Consequently any genuine strict per-copy rank savings at multiple local places on these exact weighted label tensors are already paid by coefficient weight and leave a margin at least log(2r) below the stipulated A1 global coefficient threshold. No choice of padding, multiplicities or independently optimized local precisions changes this conclusion. For uniform nonzero weights=1, h̄=0, recovering the unit obstruction. This is a strict quantitative budget calibration for the actual label scheme, not a claim that all higher-order tensors satisfy this bound (the exact two-site rank rule is essential).

## 5. Dense unit-scalar alternative shares the obstruction

To test whether sparse one-hot encoding itself causes the power failure, consider instead actual term scalar labels u_t(ω)>0, integral units at a fixed finite set of primes, distinct actual values receiving distinct scalar labels (e.g. powers of a prime outside that set). Make V_t=diag(u_t(ω)). Let u_t/u_u vary across at least two candidate positions i,j, and fix p in the set. Their unit ratios ρ_i≠ρ_j have finite difference valuation v=v_p(ρ_i−ρ_j). At power N, for each fixed tail coordinate tuple of length N−1, its ratio product R is a p-adic unit. The two residual conditions ρ_i R≡1 and ρ_j R≡1 mod p^b cannot both hold if b>v: subtracting gives v_p((ρ_i−ρ_j)R)=v<b. Thus for each tail at least one first-coordinate residual has valuation <b, giving at least r^{N−1} such diagonal positions in V_t^⊗N−V_u^⊗N. The least rational rank of any integral p^b-congruent approximant is therefore ≥r^{N−1}, by the same diagonal rank lemma. Its normalized log rank tends to log r, regardless of how small the fraction of unequal base candidates is. This holds in particular at any growing linear precision. It covers the actual case where an equality holds on some candidate (ratio1) and fails on another. If all ratios equal1 the equality is exact; if a single constant nonunit ratio or a root of unity is used, the argument is not claimed (our positive unit labels exclude negative roots). This alternative does not automatically provide exact multilinear function transport—ordinary scalar interpolation may require higher degree—and is included only as a rigorous local-rank obstruction to the tempting dense unit encoding. It confirms that sparse label support is not the sole issue.

## 6. Direction

The simplest actual source embedding with exact shared operator maps therefore supplies no strict ATA budget that can rule out a finite E collapse proof. The reason is concrete: coherent pointwise label semantics tensorizes equality **differences** in the wrong way for the required powered endpoint, and recovering that endpoint consumes exponential mixed terms or large mapped geometry; genuine weighted local savings are globally charged by their coefficient heights. A successful general attack needs higher-order/noncommutative actual labels and shared maps whose telescope at fixed proof size really separates constants as X^⊗N and whose mapped residuals admit nonzero lower-geometric approximants beyond this diagonal accounting. Neither the formal existence of A1 nor arbitrary independent local Skolem interpretations supplies that. This obstruction is directly on actual selector/Q value diagrams and precise map costs, not a reason to revert to coNP certificates or generic encoding variants.

Finite tests verify shared label application/selector/Q support, mixed-power rank counts, weighted Smith precision-budget arithmetic, and the unit-ratio lower bound. These are support checks of the external proofs; no new Lean assertion of universal ordinary PV consistency. No commit/push.

## 7. Positive signed-cancellation criterion with a true simultaneous flat sum law

The preceding obstructions suggest the exact feature a non-diagonal, signed source tensor needs. Let Ω again be the actual candidate domain with coherent complete-pair semantics; let the no-joint-success hypothesis imply a disjoint partition into first failed Q blocks I_i for i=1,...,k. Assign a placed integer tensor S_ω to every candidate by an explicit rule (ideally from available first-stage data, without knowing whether the candidate fully succeeds). All tensors have one common placement and indices. Let X=Σ_ω S_ω, and R_i=Σ_{ω∈I_i} S_ω. Under no joint success we have X=Σ_i R_i. It is sufficient to know aggregate properties of X and of the actual failed-block sums; one need not know individual later transcript successes. Signed entries and overlapping supports can make ||X||₁ much smaller than the separate block norms, unlike the earlier direct diagonal sums.

Fix a homogeneous flat H satisfying the genuine simultaneous A1 inequality and its full shared-placement sum law. Write w for its mean-width log-sum coefficient, positive in the nondegenerate placement. Suppose H(R_i)≤h_i and R_i is entrywise divisible by p^{a_{p,i}} for each selected prime p (nonnegative integers; ignore zero R_i). Under X=Σ_i R_i, expand X^⊗N as the sum over k^N words of block products. For prime p discard words whose total a-valuation ≥ceil(β_p N); the remaining integral sum Y_p is congruent to X^⊗N at this precision. The retained words of type q have common upper geometric value NΣ_i q_i h_i. Their number is at most exp(N Ent(q)); there are at most (N+1)^k types. Repeated use of the full flat sum law (not the failed Crofton preflat) therefore yields

    H(Y_p)/N ≤ max_{q: Σ_i q_i a_{p,i}≤β_p+1/N} [Σ_i q_i h_i+w Ent(q)] + O(log(N+1)/N).

Zero approximants are harmless. This is a genuine simultaneous multi-prime, finite-per-copy type bound from actual first-failure aggregate tensors. If the constrained maxima lie strictly below H(X) and Σ_p β_p log p > log||X||₁, A1 rules out the no-joint-success hypothesis. The conclusion is a real actual candidate outside the failure partition, hence a coherent joint success (assuming the catalogue really includes all required actual native checks). All constants and placements fixed per diagram; dimension grows under N powers and the O(log N) type count is uniform.

A convenient sufficient calibration is H(X)=w logΣ_i exp(h_i/w), the upper sum-law envelope. Let q_i*=exp(h_i/w)/Σ_j exp(h_j/w), the unique entropy maximizer on the simplex (strict concavity). For every prime with μ_p=Σ_i q_i* a_{p,i}>0, any β_p<μ_p cuts the unique maximum out and gives a strict gap by compactness. Thus if

    Σ_p μ_p log p > log||X||₁,

choose slightly smaller β_p≥0 and obtain the desired contradiction. For exact contents on all relevant primes the left side equals Σ_i q_i* log cont(R_i). In the general case H(X) may be lower than the sum-law envelope, so the actual constrained maxima condition—not merely exceeding mean valuations—must be checked. This signed type-discard calculation is the sought concrete use of ATA, and identifies a potential structural advance beyond diagonal unit labels. It does not manufacture the aggregate bounds from arbitrary E terms.

ROOT's actual E1470 two-reply witness cube example uses complementary diagonal rank-2 projections P,Q on four labels, t=2, m=20, and first-stage pair labels

    T10=P, T11=(2^m−1)P, T00=3^m Q,
    T01=(2^t−2^m)P+(3^t−3^m)Q.

Their total X=2^t P+3^t Q has H(X)=log4 and ||X||₁=26. The two explicit first-failure blocks a=1 and (a=0,b=0) aggregate to R1=2^m P and R2=3^m Q. Their rank bounds h1=h2=log2 and q*=(1/2,1/2), so μ_2=μ_3=m/2. Choose both β= m/4=5; the retained type cap is 1/4 and log2+binary_entropy(1/4)<log4, while 5 log6>log26. This confirms the genuine numerical strict-budget mechanism at the actual four-choice source example. The field ranks of X and the putative failed-block sum agree at all prime characteristics, and they agree modulo 4 and9 because 3^(m−t)≡1 mod4 and 2^(m−t)≡1 mod9. They differ as integral matrices. Ordinary A1 already gives an applicable impossibility test if the two blocks exhausted the catalogue.

**Noncircularity condition.** The known pattern (0,1) is explicitly outside the two syntactic failure blocks in that toy; E1470 independently confirms it succeeds, and its residual label T01 was chosen nonzero. Thus this is a proof-pattern demonstration, not an independent existence proof for an unknown stage. In general the first-failure indicator rows satisfy 1_Ω=Σ_i 1_{I_i} if the catalogue has no success. For any label assignment, that row relation implies X=Σ_i R_i. Conversely, prescribing inconsistent aggregates X,R_i in a linear label system is feasible only if some candidate is outside the partition; simply choosing one exceptional label by first identifying a missing pattern would presuppose the desired conclusion. An effective noncircular use needs a uniform source-derived label rule and verified aggregate bounds independent of knowing any candidate outside all failures (e.g. symbolic first-stage signed contractions with failure-type content/geometry bounds), rather than arbitrary backwards interpolation into an already identified complement. The exact condition above isolates what must be proved. It is a meaningful signed ATA target, but no theorem that ordinary selector/Q proof syntax always gives it has been established.
