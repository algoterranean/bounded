# A2590 — Explicit deterministic tape hitting for actual affine/Fourier local subpacks

**Result:** On a concrete geometric source class one can eliminate the extra PromiseBPP=P / hard-E derandomization premise of ROOT2583 RLSC. Retain the actual globally safe native checker R, actual physical controller, literal marked historical Val, raw subroster equality and residual receipts. Suppose the randomized local producer's *verified per-occurrence inclusion event* contains an affine subspace of Boolean random tapes of codimension O(log m), on common infinitely many seeds for every required roster/neighborhood. A uniformly constructible polynomial list of tapes hits all such flats without knowing their equations. Evaluate and really verify every resulting subpack and use ROOT2583's positive-priority aggregate and composite local-safe R′ to obtain LFIP-positive native BinaryTDec (specified S2PlusExtra) and, with P≠NP, independence. More generally a spectral-norm-bounded Fourier minorant of the event suffices. This is a source-specific sufficient condition, not a derivation for every literal SAT roster. RLSC only requires inverse-polynomial density, not affine containment or spectral certificate. The extra geometric source property remains unknown in general. No unconditional P vs NP conclusion.

The finite-field construction below is the standard elementary small-bias construction; compare [Naor–Naor, Small-bias probability spaces](https://www.wisdom.weizmann.ac.il/~naor/PAPERS/bias.pdf) and standard additive-character/sample-space theory. We give the full elementary character calculation instead of appealing to a derandomization conjecture. Its application to the actual paid native controller and local safety transfer is project-specific, not a novelty claim for small-bias generators.

## 1. Actual source hypothesis, common seed and paid coordinates

For each fixed actual legal unary FP roster G and infinite unary P neighborhood S, fix one randomized ordinary polynomial-time producer A on 1^m with B(m)≤m^{O(1)} actual random bits (pad unused bits). Its output is the same literal selected occurrence indices, subroster, checked positive assignments and original R-accepted residual receipt as ROOT2583. For each occurrence i in G(m), E_{m,i}⊂F₂^{B(m)} is the actual successful inclusion event: the emitted subpack passes all native Val, row/occurrence and R tests and contains i. Confidence, rank and claimed support without checked membership do not count.

Assume for some fixed c and infinitely many common m∈S, each occurrence i has an affine solution set L_{m,i}={u:A_i u=b_i}⊂E_{m,i} of rank k_i≤c log₂(m+2). The matrices and offsets may differ arbitrarily across i,m, need not be supplied or efficiently computable, and constrain any linear forms of the full actual random tape. Require consistency of the affine equations (nonempty flat). Because A is fixed and its data are polynomial in m, these are actual paid FP inclusion predicates. This assumption is stronger than RLSC density, but need not provide uniform constructive certificates of the flats: finding a hit will use only the output verifier. Require common good m, not different infinite subsequences per occurrence.

## 2. Explicit field generator and hitting proof

For B≥1 and integer k bound, choose power q=2^s≥2^{k+1}B rounded up, field K=F_q. Enumerate all q² pairs (x,y)∈K². For each produce the literal B-bit tape

    u_j(x,y)=Tr_{K/F₂}(y x^j), 0≤j<B.

Use field arithmetic on s-bit words. Uniformly construct an irreducible polynomial of degree s: even exhaustive search over monic candidates and trial divisors of degree≤s/2 costs 2^{O(s)} operations. Here s=O(log m) since B is polynomial and k=ceil(c log m), so this is ordinary polynomial time in unary m. Enumerate repeated tapes as a multiset; every operation and output paid. B=0 has the unique empty tape.

For a nonzero character indexed by a∈F₂^B,

    χ_a(u)=(-1)^{Σ_j a_j u_j},
    E_{x,y} χ_a(u(x,y))=Pr_x[Σ_j a_j x^j=0]≤(B−1)/q.

For fixed x, nonzero scalar C=Σ_j a_j x^j multiplies uniform y bijectively; field trace is a nonzero F₂-linear map and hence balanced. Expected sign is then zero, or one when C=0. The trace polynomial T(X)=X+X²+...+X^(2^{s−1}) is nonzero of degree<q, so cannot vanish at every field element; for s=1 it is just X. The character polynomial is nonzero since a≠0, degree≤B−1, hence has at most B−1 roots. This gives ε-bias with ε≤B/q. No random assumption, nonuniform generator advice or arbitrary prime moduli needed.

For an affine rank-r system discard redundant equations to get independent rows. Its indicator exactly

    1_L(u)=2^{-r} Σ_{v∈F₂^r} (-1)^{v·b_i} χ_{A_i^T v}(u).

Sum the signed characters of the actual residual vector A_i u−b_i: each mismatched bit contributes 1−1=0; all-zero contributes 2^r. Independence makes A_i^T v nonzero for each nonzero v. Hence

    Pr_generator[u∈L] ≥2^{-r} − ε(1−2^{-r}) ≥2^{-k}−B/q>0.

Every such flat is hit independently of unknown equations. For fixed c choose k=ceil(c log₂(m+2)); run the fixed sampler on all generator tapes, independently verify each actual subpack and union valid occurrence coverage. This polynomial deterministic routine covers all rows on every good m and rejects when coverage fails otherwise. All data paid since q² and each A output are polynomial. For all G,S it returns a covering verified subpack list on infinitely many m∈S. No PromiseBPP=P or hardness assumption. This handles affine rows of arbitrary support size and variable order; codimension not ambient tape length controls cost. A coordinate-local k-wise independent generator need not hit arbitrary nonlocal parity constraints; small-bias is the relevant tool.

## 3. Spectral minorant extension, ATA and boundary

Let χ_a be the normalized Boolean Fourier basis. Suppose instead each actual row event E has a real (or rational) function g with pointwise g≤1_E, uniform mean ĝ(0)≥(m+2)^{-c}, and Fourier norm Σ_a|ĝ(a)|≤(m+2)^d for fixed d. g may be signed and need not be efficiently evaluable; it is a genuine lower support certificate, not arbitrary numerical correlation. Choose q≥2B(m+2)^{c+d}, rounded up to power two. Then

    E_generator g=ĝ(0)+Σ_{a≠0}ĝ(a) E_generator χ_a
                 ≥(m+2)^{-c}−(B/q)(m+2)^d>0.

Because g≤1_E, at least one actual generated tape hits E. The same polynomial verified coverage routine works without being supplied g. An affine indicator has Fourier norm exactly 1 regardless of rank; for O(log m) codimension it has polynomially many explicit characters. Positive combinations of certified flat indicators can give useful minorants; arbitrary sums/products can destroy the bound. This is a different geometric target from full Val matrix factor width or arbitrary rank/height: on actual random-tape argument control positive verified inclusion mass per unit of Boolean Fourier ℓ₁. Product over independent copies multiplies the norm; divergent tensor powers require paying the resulting bound (or a proof-specific margin/cancellation theorem). Low witness-relation rank alone gives no suitable minorant.

RLSC mass alone doesn't imply the affine-flat property. A dense random subset of F₂^B has probability ≈1/2 but overwhelmingly no flat of codimension k=O(log B): at most 2^{O(B²)} affine subspaces, and every such flat contains ≥2^{B−k} tapes, so the probability it is contained in the random subset is 2^{-2^{B−k}}. Union bound proves this counting obstruction (not a claim such random subset is an FP verifier). Thus inverse-poly success probability cannot by itself justify this tape generator. No general actual FP-source spectral-minorant theorem is known.

## 4. Exact controller consequence and actual fixture

Each deterministic covering list yields the exact ROOT2583 aggregate: mark each occurrence positive if any valid subpack marks it positive and extract its actual checked witness. Every negative occurrence has a valid originally R-negative subpack. New fixed P checker R′ verifies full recorded roster/mask, all subrosters, actual Val/R tests, literal embeddings/coverage and outer residual equality. On fixed prefix/recipe data a first-hit false NO can be lifted into the aggregate residual, projected into a recorded negative occurrence, and lifted from that row to an original R-accepted subpack. Enumerate fixed menus and stage prefix in one fixed FP unary conflict finder. Global eventual safety of R excludes all these selected local conflicts. **Only local safety** of R′ follows, not GlobalSafety for arbitrary unrepresented/gigantic receipts. This is the previous exact ROOT2583/A2582 mathematical assembly: deterministic successful aggregate producer on infinite P refinements for each roster yields common-U bounded first-hit coverage, and LFIP supplies represented decision correctness and the actual physical C2471 BinaryTDec model. Neither the literal D sentence nor controller architecture is changed, other than its already allowed checker routine parameter R′. No actual random oracle remains in the model. This uses the earlier archive theorem, not a new full native replay.

Concrete **restricted source**: explicit polynomial-size roster where positive rows are actual Boolean CNFs representing affine systems of rank O(log m) on assignment bits (with paid exact witness length), and all remaining rows have an available actual original R-accepted singleton negative receipt. Sampler chooses row index using O(log m) bits, then assignment of required width using padded B polynomial. On a positive row emit singleton subpack iff actual Val; on known negative row emit actual checked receipt. Inclusion event contains row-index constraints plus affine witness equations on assignment bits, total codimension O(log m); negative event includes only the index constraints. This requires actual negative receipt production; not arbitrary mixed SAT classification. Direct linear algebra may be easier here than tape enumeration; the field proof matters when affine fibers arise as source structural theorem but not efficiently extracted. Allows arbitrary affine tape preprocessing and nonlocal XOR gadgets if actual successful inclusion still contains the certified fiber. Arbitrary augmented formulas, negative receipt generation and arbitrary sources remain unresolved.

## 5. Verification

SmallBias.lean seven clean Std audit prints (one axiom-free); exact character sum on Boolean residuals, sign/XOR product, signed error accumulation, positive signal survives and finite positive minorant implies hit. Field construction/root bound, Fourier expansion of arbitrary functions, asymptotic algorithm and actual archive assembly are external mathematical arguments, not full Lean developments. controls.py constructs GF(2^s) by exhaustive irreducibility test, enumerates field seeds, exact trace bits and Walsh transform, verifies marked C1201/Q.val on actual pairwise XOR CNFs plus one syntactically contradictory native singleton receipt. Exact 65,536 field seed pairs, 127 nonzero character bias bounds, 128 raw per-tape inclusion/affine equivalences, per-occurrence actual successful seed counts [8064,3968,4160,16384], 32,004 arbitrary rank-two affine cosets hit. Finite control is literal compatibility, not global source premise. No push.
