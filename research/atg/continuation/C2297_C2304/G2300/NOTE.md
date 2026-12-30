# G2300 — Fixed-precision Newton isolation and Smith-profile tensor amplification of actual mixed histories

**Refocus on GLN's tensor-power degeneration and modular rank.** The previous G2204 theorem encoded a full mixed-witness half-identity and required recovery at growing modulus 2^(k+1). ROOT2199 gave exact, loss-free interpolation at fixed prime using unramified extensions. This result removes a remaining precision assumption in *both* directions: a **fixed input coefficient precision** suffices for a coherent deformation with a strict Newton gap, and **fixed precision Smith profiles at evaluation nodes** suffice to upper-bound the amplified width. This is a concrete arithmetic budget a hypothetical proof-source normalization would need to satisfy. We do not derive that budget for arbitrary PV₁ proof sources, and no ordinary independence theorem follows here.

## 1. Source-derived weighted polynomial (not an invented matrix)

Use exactly G2204's actual historical raw predicate B_t[x,y], R1436 conditional canonical section/retraction, t(a,b)=a≠b for independent n-bit witnesses, with y=0. G2204 gives C(a,b)=2+2t=4J−2I on M=2^n independent a,b coordinates. In contrast to a pure tensor power of C, apply one fixed **local polynomial weighting on the actual x-witness leg**:
- x=1: 4+z+z²;
- x=2: 4+z;
- x=3,4: z;
- other labels: 0.

All these accepted x choices are genuine raw Val witnesses: x=1,2 always, x=3,4 exactly when t=1. No unknown membership oracle, index-dependent weight, or fabricated history. Thus the projected actual mixed history matrix polynomial is

    P(z) = 8J + (4J−2I)z + J z².

It has nonzero degree-zero terms and unit degree-two terms, so the middle degree is not the ordinary lowest nonzero polynomial coefficient. The middle coefficient is 2I modulo 4. This weighting is genuinely a GLN local polynomial image with a *p-adic weighted* isolated degree rather than ordinary degeneration of a strictly initial coefficient. The actual historical raw relation and native always-YES control are replayed; transfer to an unknown winning native W is only the prior conditional R1436 exact section, not a new execution of W.

## 2. Fixed input precision suffices for a coherent polynomial approximation

Let A(z) = sum_(j=0)^D A_j z^j be an integral matrix polynomial, with target degree d and A_d ≡ p^v U mod p^(v+1), U invertible over F_p, v≥0. Use entrywise divisibility, with valuation of a matrix the minimum valuation of its entries (infinity for zero). Assume a rational slope λ such that

    val_p(A_j) + λ(j−d) > v        for j≠d.

For each copy i allow a possibly different degree-≤D integral coherent approximation A'_i with coefficientwise errors all divisible by p^s, where

    s > v + max_{0≤j≤D} λ(d−j).

In particular s≥v+1. The approximation preserves strict off-degree valuation and the target congruence. For the degree dk coefficient in tensor product of k such approximations, every term corresponds to exponents j_1+…+j_k=dk. The sum of slope offsets cancels. The all-central term is p^(vk) U^⊗k mod p^(vk+1); any noncentral term has strictly greater total integral valuation than vk. Therefore

    [z^(dk)] (A'_1(z)⊗…⊗A'_k(z)) ≡ p^(vk) U^⊗k  mod p^(vk+1).

This is true for distinct coherent approximations on different copies. The lower coefficient precision s is fixed, not increased with k. This is the point at which the GLN degeneration-style target coefficient remains stable against genuine approximation errors; it is not necessary that off-degree coefficients are zero or all divisible p^v.

For the actual P, use p=2, d=v=1, λ=3/2, s=3. There is an especially elementary count: a low-degree factor has valuation≥3, a central factor≥1, high-degree factor≥0. In any degree-k term the counts a,b,c of degrees 0,1,2 satisfy a+b+c=k and b+2c=k, hence a=c. If this is noncentral then a≥1, and its valuation is ≥3a+b=k+a≥k+1. Thus any integral degree-two coherent perturbation P'_i ≡ P coefficientwise mod8 preserves the actual scaled middle tensor at precision 2^(k+1).

**Sharp limits.** If strict gap is replaced by equality, contamination may survive. For A_0=4E_11, A_1=2I, A_2=E_22, the (0,1)-grouped diagonal entry of [z²]A^⊗2 is 8≡0 mod8, not 4. If we have unrelated evaluation-only mod8 approximations and interpolate their powers, coherence fails: actual extension-ring control perturbs one factor at one node by 8 when k=4 and spoils [z⁴] at precision 32. Agreement on finite base-ring nodes is also insufficient (ROOT2199 base alias). This theorem does not magically amplify arbitrary modular rank or arbitrary nodewise noise.

## 3. Fixed evaluation precision controls the entire amplified rank budget

Let R_S be the unramified extension ring of ROOT2199 at precision S=vk+1, with enough distinct residue nodes for Dk+1 evaluations. Interpolation coefficients are units' rational polynomial expressions **in the ring**, not division by p. Use the coefficient identity in §2 over R_S.

At any node z_j and copy i, know only the Smith pivot valuations truncated at a **fixed precision** h, a list a_{ij1},…,a_{ijM} in [0,h]; zero pivots mod p^h get value h, meaning actual valuation ≥h or zero. It is unnecessary to know all higher digits or actual lifted Smith transformations. Why these are valid lower bounds: lift the unramified ring to the DVR O=Z_(p)[X]/(f), with f monic and irreducible mod p (hence over Q); reduction is the field F_(p^m). Every nonzero element has its valuation from the free coefficient basis, and an element of valuation zero has inverse via the multiplication-matrix adjugate/determinant (unit mod p). Pick a smallest-valuation pivot and eliminate by dividing entries known divisible by its p-power and inverting the unit part. Iterate; this gives diagonal powers of p by invertible O operations. Reducing modulo p^h gives exactly the truncated Smith pivots, and alternatively working directly in the finite chain ring gives same list. No irrational p-adic computation or nonunit division in interpolation. For purely mathematical rank estimates even rank≤r over Q(z) implies rank≤r over the local fraction field at every unramified node (vanishing minors), so DVR Smith elimination yields modular width≤r regardless of denominators in a rational factorization; that weaker generic rank premise isn't needed for the following bound.

Tensor product Smith transforms are invertible. A diagonal tensor pivot survives modulo p^S iff actual valuation sum <S. Since truncated valuations are lower bounds, the minimal factor-width of the node tensor is at most

    # { (ℓ_1,…,ℓ_k) : Σ_i a_{ijℓ_i} ≤ vk }
      ≤ ∏_i (x^(−v) Σ_(ℓ=1)^M x^(a_{ijℓ}))       for 0<x≤1.

Each low-valuation tuple contributes at least 1 to the weighted count with factor x^(Σa−vk). Exact conditional node width can be found by convolution of the finite truncated pivot count polynomials, summing degrees ≤vk; the above is its simple entropy/tilting upper bound. Node uncertainty at large valuation only overcounts, it never invalidates the upper bound. This is true also when copies have distinct coherent approximations and profiles.

The actual extracted output p^(vk) times an invertible M^k×M^k matrix modulo p^(vk+1) has image the entire socle p^(vk) R_S^(M^k), so its factor-width is at least M^k over the extension itself. Smith generator count proves this (a submodule of a module generated by r elements over a chain ring has generator number≤r); width exactly M^k. Summing evaluated matrices with interpolation weights gives lower bound

    M^k ≤ Σ_{j=0}^{Dk} ∏_i (x_j^(−v) Σ_ℓ x_j^(a_{ijℓ})).

Here each x_j may be optimized separately; summation first is important. If descending factors to base ring multiply by extension degree m=O(log k), as in ROOT2199; the extension-ring rank contradiction itself needs no descent. This is a **fixed precision** source budget criterion, not requiring high-precision width ≤r for each node. For identical profiles with rate ≤M(1−δ) uniformly in nodes/copies, sufficient k has (Dk+1)(1−δ)^k<1, then contradiction.

## 4. Concrete modular rank criterion for the genuine half-identity

For p=2, v=1, h=2, M×M square, let r_1 be rank mod 2 (=unit pivots), r_2 factor width mod 4 (=pivots with valuation <2). Fixed mod4 data alone gives truncated profile
    0: r_1;    1: r_2−r_1;    2: M−r_2.
A proof-sensitive source normalization supplying **r_1+r_2 ≤ (1−ε)M** uniformly at unramified interpolation nodes, with coherent degree-two coefficient agreement mod8 as in §2, would yield a strict exponential obstruction. Indeed normalized weight rate at x=1−δ is
    (r_1/M)/x + (r_2−r_1)/M + ((M−r_2)/M)x
      = 1 + δ (r_1/(Mx) − (M−r_2)/M).
For δ=ε/4, 0<ε≤1, we have (r_1/M)/x ≤ r_1/M+ε/3, while (M−r_2−r_1)/M≥ε. Hence rate ≤1−ε²/6. Only k polynomial in ε^(−1) times logarithmic overhead needed for (2k+1)(1−ε²/6)^k<1 (in particular constant k for fixed ε), even when M=2^n. Detecting determinant coefficient instead would generally use DM+1 interpolation nodes, exponential in n; exact generic-rank contradiction for a full square target may of course also have a direct determinant proof without tensor powers. Our point is the bounded number of evaluation nodes and copy-count-dependent fixed-precision profile budget, not a new determinant theorem. At x=1/2 the simpler sufficient condition is 2r_1+r_2<M by exact integer weights (4,2,1). Example hypothetical M=4 profile [0,2,2,2] gives rate≤7/2; k=32 already suffices with 65 nodes.

**Why field rank alone does not do this even for genuine raw Q histories.** At a node t having nonzero residue and n≥2, actual P(t) = aJ−2tI with a=8+4t+t² a unit. One unit pivot; eliminating it leaves −2t(I+uJ_{M−1}) for u=a/(a−2t) a unit. Modulo 2 this residual after exact 2 division has rank M−2 (I+J on odd number of coordinates). The last pivot val≥2, and determinant valuation exactly M since eigenvalues −2t with multiplicity M−1 and Ma−2t of valuation1 for 4|M. Thus exact profile [0,1^(M−2),2], mean valuation exactly1. In fixed mod4 data this gives r_1=1, r_2=M−1, and weighted rate x⁻¹+(M−2)+x≥M. This holds for any coherent mod8 approximation at the actual nodes. A claimed low-rank source budget must genuinely control the next arithmetic precision too. In this particular calibration even a direct node check disproves any strict global profile deficit; tensor theorem is for broader coherent deformations, not claiming such a deficit exists in P itself. It isolates the precise stronger condition needed, not just an arbitrary low-width assumption from a short source description.

## 5. Relation to target proof/source bridge and checks

The useful improvement over proof-source abstract modular rank is **an explicit fixed mod2/mod4 rank target plus fixed mod8 coherent deformation error**: if native proof-source structure entails the uniform strict deficit and preserves the mixed half-identity coefficient, exponential amplification can contradict it without demanding ever-growing precision in the input coefficient or in every evaluation width certificate. But the source must actually yield a coherent polynomial image and profiles on unramified evaluations, not just rank over the base field, low bit-length, or FP parser. G2204 actual mixed count already saturates the generic mean; no unrestricted source transfer, independence or proof-complexity separation obtained. This is directly focused on the GLN degeneration and modular rank findings (ROOT2199, G2204), rather than another restricted model construction. Pinned GLN source [Degeneration.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/Spectral/Degeneration.lean) as previously inspected; standard interpolation and Smith elimination not claimed new mathematical facts. No new GLN build.

check.py executes the actual old G2204 raw mixed CNF with n=1,2, both independent a,b coordinates, actual Val over all tested x and gate checks. 320 actual raw comparisons, 6 full old packed Q, 62 genuine same-trace substitutions. It extracts the weighted polynomial from actual witnesses. For successive copies k=1..4 (n=1) and k=1,2 (n=2), independent coherent mod8 coefficient perturbations, 612 matrix entries over exact unramified evaluation/interpolation at 2^(k+1), independent exact integer convolution and exact target parity match. Native source width not inferred; mathematical Smith pivot elimination controls produce each evaluated tensor width and independently check it below **single-copy mod4-only truncated-profile bound**, with generic unit-node profile [0,1,1,2] for n=2. Sharp nonstrict and noncoherent precision failures verified; strict hypothetical profile k=32 validated by integer convolution and rational weighted bound. Newton.lean gives 11 named local arithmetic checks (standard Lean propext/Quot.sound, no sorryAx), supporting valuation-counting and modular arithmetic; general DVR/Smith/interpolation tensor theorem and proof-source implications mathematical, not fully mechanized. No commit/push.
