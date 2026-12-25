# E963 — Exact p-power algebraic degrees in genuine bounded-arithmetic countermodels

## Main theorem

For every separately fixed standard prime p and integer k≥1, let m=p^k. There is an explicit standard transcendental formal power series over F_p(X), built by interleaving a Liouville-slope rotation word with the classical sparse generalized Artin–Schreier series, for which a genuine common canonical length-initial model of PV₁/TV⁰ and the fixed finite bounded-arithmetic levels covered by Z800/Z820 has **exact visible algebraic degree m**: an actually checked nonzero equation of Y-degree m holds coefficientwise on every represented index, but EVERY represented nonzero polynomial of lower Y-degree has an actual nonzero coefficient certificate. The same model retains natural unbounded Hankel rank and no finite-dimensional stationary F_p matrix-product representation.

Ordinary unary coefficient indices work for the classical factorial Liouville slope; binary-index formulations also work jointly for E945's explicitly faster approximable ultra-Liouville slope, using actual Frobenius-sparse coefficient calculation of the degree-m equation. Lower-degree candidate equations need not be sparse/Frobenius: each has a genuine small coefficient error, so a complete ordinary truncated coefficient certificate is retained even when the index itself is represented in binary. No generic nonlinear exponentially indexed coefficient collection assumed.

The exact modeled degree follows from an explicit m×m polynomial multiplication determinant (Artin–Schreier norm), with a uniform polynomial-in-literal-code-degree valuation bound. This extends E954's degree two example to the whole separately fixed p-power degree hierarchy, using one fixed natural sparse series T_m per degree, not a claim that a single sequence realizes every degree, all arbitrary non-p-power degrees, or an internally quantified variable p/k. Standard transcendence vs actual modeled algebraicity is unconditional independence in the specified sound theories; no P vs NP or general tensor rank theorem.

## 1. Standard target and efficient actual evaluation

Let α be the classical Liouville constant of E945, or its explicit ultra-Liouville variant. Write s_n=floor((n+1)α)−floor(nα) for the mechanical word. E945 constructs an actual binary FP procedure for s_n by one-sided rational approximant comparison and capped integer arithmetic, with no real-number oracle; its ordinary unary version follows.

Define the sparse generalized Artin–Schreier series

    T(X)=Σ_{j≥0} X^(m^j) ∈ F_p[[X]],
    T^m − T + X = 0.

The latter is the exact Frobenius identity (m=p^k), including t_0=0 and t_1=1. Its bits t_n are 1 iff n is a power of the fixed m; binary evaluation is an ordinary polynomial-time test (for n≥1 repeatedly divide by fixed m when divisible until reaching 1; n=0 rejects). Mean of t_n is zero, since the number of powers up to N is O(log N).

Interleave at fixed stride m:

    a_(mn)=s_n,
    a_(mn+1)=t_n,
    a_(mn+r)=0 for 2≤r<m.

The residue classes are disjoint, including m=2. Thus A(X)=Σ a_n X^n=S(X^m)+X T(X^m), actual binary FP values via fixed remainder/quotient and the two elementary target algorithms. Actual mean is α/m irrational, since the s-term contributes mean α/m, t-term density zero and the other residues zero. Partial final block changes mean by O(1/N). E954 proves rational limiting mean for any p-automatic bit sequence: read all length-k base-p words through an output automaton with leading zeros ignored; the actual average over [0,p^k) is e M^k b for rational stochastic M. Abel mean (1−z)e(I−zM)^{-1}b has the same limit if mean exists, and rational function finite limit at z=1 is rational. Consequently a is not p-automatic.

Primary Christol–Kamae–Mendès France–Rauzy theorem, *Suites algébriques, automates et substitutions*, BSMF 108 (1980), Theorem1 [primary article](https://www.numdam.org/item/BSMF_1980__108__401_0/), [full PDF](https://www.numdam.org/article/BSMF_1980__108__401_0.pdf), states algebraicity of an F_p formal series over F_p(X) iff its coefficients are p-automatic. Hence **standard A is transcendental over F_p(X)** for every fixed pair p,k and either α. Standard truth uses the classical external theorem; no internal PV proof of Christol claimed.

## 2. Exact algebraic equation for strongly accurate approximants

Let rational mechanical approximant s^(j) from E945 have period q (q=q_j), prefix-label polynomial V(X)=Σ_{i<q}v_i X^i with v_i∈{0,1}, corresponding rational series S_j(X)=V(X)/(1−X^q), exact agreement s^(j)_n=s_n for all n≤H_j. All q positions are literal; q is an actual unary dimension in the code. This section applies to any standard q,v, not only actual Liouville approximants.

Put D(X)=1−X^(m q), N(X)=V(X^m), and U(X)=T(X^m)=T(X)^m=T(X)−X. Then

    U^m−U+X^m=0,
    A_j(X)=N(X)/D(X)+X U(X).

The constant term of D is 1; no Laurent denominator effect. A_j is the actual interleaving of the periodic v with exact sparse t and zero residues. With full polynomials, substitution gives the genuinely exact identity

    G_j(X,Y)=(D Y−N)^m − (X D)^(m−1)(D Y−N) + X^m (X D)^m,
    G_j(X,A_j)=0.

Indeed DY−N=XD U, so expression at A_j is (XD)^m(U^m−U+X^m). The leading Y^m coefficient D^m is nonzero. In characteristic p, Frobenius m=p^k gives (DY−N)^m=D^m Y^m−N^m; hence the only possible Y exponents are 0,1,m. All actual X degrees are bounded, for example ≤m²q+2m, and the dense polynomial code length is O_m(q+1) for fixed m and p, charging all entries including zeros.

The actual target word and A_j agree through coefficient index m(H_j+1)−1, since at each block 0≤n≤H_j the first residue s matches and other residues exactly match the fixed t/zeros. Substitution of any finite polynomial in ordinary formal power series is prefix-local: coefficient n depends only on input coefficients through n. Consequently G_j(X,A) has actual zero coefficients through that horizon. This is exact coefficient equality, not numerical approximate evaluation.

Classical α yields H_j≈q_j^j/4, exceeding every fixed polynomial in q_j or dense G_j code length. Ultra α* of E945 has log H_j on order 10^(q_j), exceeding every fixed polynomial in q_j; in that variant target and A_j agree even at every binary index whose length is at most any preassigned fixed polynomial in the literal period/equation description size, for sufficiently large j. Periodic label bits are literal actual rational floors; no diagonal labels of candidate programs.

## 3. Irreducibility and actual finite norm-degree error certificate

This is the main new ingredient beyond the degree upper relation. It is a **uniform finite lower-degree error bound** for A_j, valid even for a nonstandard approximant description under elementary transfer.

### 3.1. Exact degree m of the Artin–Schreier component

Over K=F_p(X), polynomial Y^m−Y+X is irreducible. For an elementary proof put Z=1/Y and t=1/X. Since the constant term X is nonzero over K, reciprocal transformation is legitimate for any factorization. Multiplying by t Z^m gives the monic polynomial

    Z^m − t Z^(m−1) + t.

It is Eisenstein at t in the principal polynomial ring F_p[t]: every nonleading coefficient is divisible by t and constant coefficient t is not divisible by t². Thus irreducible over F_p(t)=K, whence the original polynomial irreducible. Identical proof works with constants in the fixed field F_m (or any fixed finite constant extension), if desired. T is a root, so has degree m. Since U=T−X, K(U)=K(T); the polynomial U^m−U+X^m is consequently irreducible over K, monic degree m. In the optional constant extension F_m(X), its roots are U+c for c∈F_m because c^m=c.

All these are ordinary standard field proofs; no internal irreducibility theorem for nonstandard p/k is invoked. m is fixed throughout the construction.

### 3.2. Polynomial degree bound for an arbitrary lower-degree contender

Let C(X,Y) be any literal nonzero polynomial over F_p, actual Y-degree r<m and X-degree≤h. Define in the variable Z

    B(X,Z)=D(X)^r C(X,N(X)/D(X)+X Z).

This is a polynomial in F_p[X,Z], by expanding terms. Over K, affine substitution Y↦N/D+XZ is invertible (X≠0), and D is nonzero, so B≠0, degree_Z=r<m. Since U has degree m, B(X,U)≠0. In total degree (both X,Z assigned weight1),

    deg B ≤ beta := h + r(mq+2).

Indeed each monomial coefficient term has at most h from C_i(X), degree mq per D factor, and total degree≤mq+2 for N+XD Z. No bound on coefficients of C beyond the given literal field encoding is needed.

Use **actual multiplication norm determinant**, entirely over F_p[X] without needing a splitting-field oracle. In the quotient by monic relation

    J(X,Z)=Z^m−Z+X^m,

use basis 1,Z,…,Z^(m−1). For each j<m reduce B Z^j by the actual rule Z^m=Z−X^m, recording coefficients of the remainder as column j of a literal m×m matrix L_B(X) with entries in F_p[X]. The rule never increases total degree: for X^i Z^u, u≥m, the two new terms have degrees i+u−m+1 and i+u respectively, and Z exponent strictly drops. Thus every entry of L_B has X-degree at most beta+m−1. Over K this is exactly multiplication by nonzero B(X,U) in the degree-m field K(U), so the matrix is invertible. Its determinant

    R(X)=det L_B(X)

is a genuine nonzero polynomial in F_p[X], with

    deg R ≤ m(beta+m−1) = m[h+r(mq+2)+m−1].

The determinant is the field norm; alternatively over F_m the product of the m conjugates B(X,U+c) gives the same norm. No need to generate any splitting field coefficients to check it. Because m is fixed, all of these finite polynomials and the explicit determinant/adjugate calculations have polynomial description size and computation time in the literal candidate/period descriptions (fixed m!, finite products of polynomial arrays, each field operation actual). We use a real norm matrix, not an asserted diagonalization or analytic approximation.

Put w=adj(L_B)e_0 where e_0 is basis column for 1, and W(X,Z)=Σ_{i<m} w_i(X) Z^i. The actual adjugate identity L_B w=R e_0 means

    B(X,Z) W(X,Z) ≡ R(X) mod J(X,Z).

Evaluating at the actual formal power series U, which is a root of J, gives B(X,U)W(X,U)=R(X). Both factors are nonzero formal power series with **nonnegative X-valuation**, because both are polynomials in X,U and U∈F_p[[X]]. No divisions by X in this identity; the only denominator D was cleared. Therefore

    ord_X C(X,A_j) = ord_X B(X,U) ≤ ord_X R(X) ≤ deg R.

The first equality holds since D(0)=1, multiplication by D^r preserves valuation. Hence every nonzero lower-Y-degree candidate C has a genuine nonzero coefficient at numeric index

    n ≤ BOUND(h,q,m) := m[h+(m−1)(mq+2)+m−1].

This is a fixed linear polynomial in h and q for fixed m. Works also r=0, including degree zero nonzero constant. It is a directly proved **uniform standard certificate horizon**. All coefficients of A_j up to that index are computable from the literal period v by bounded integer remainder, fixed sparse T and block phases. Compute actual truncated Cauchy convolution, or use the adjugate valuation argument to guarantee a nonzero and find it by scanning that explicit polynomial range. All witness arrays and actual computation certificates are polynomial in literal code lengths (h,q,r and framing), not only bounded error existence with uncharged arithmetic.

For clarity, the norm proof mathematically entails a fully finite standard search: construct B and reduce its products to L_B, calculate actual polynomial determinant and adjugate, then generate the literal A_j prefix through n=BOUND and test all coefficients of C(X,A_j) through that index. No symbolic unknown series needs to be numerically inspected beyond this finite prefix. Correctness follows from the standard formal valuation argument; we do not assert PV₁ has already verified Eisenstein/Artin–Schreier algebraic irreducibility internally. Canonical elementary transfer of the resulting standard finite-error theorem suffices below.

## 4. Actual joint canonical model: exact algebraic degree m

Use E954's actual coefficient checker: dense polynomial coefficient rows with unary degree dimensions charged, fixed ground field F_p. Ordinary unary index n supplies actual bits/prefix and truncated Cauchy product rows, with cumulative field-sum certificates. All have polynomial literal size/generation time in n and P. For compressed binary index n, that general branch remains a supplied full-prefix certificate (potentially huge); verify length framing before scanning and never assume general binary coefficient totality. Also admit the valid Frobenius-special branch for Y exponents {0,1,m}: in characteristic p, (Σ a_i X^i)^m=Σ a_i^m X^(mi), and a_i∈F_p implies a_i^m=a_i. Each actual target coefficient for this shape is a polynomial number of shifted binary target queries, with term of exponent m using divisibility by m and exact quotient. Thus actual coefficient certificates checking G_j shape with arbitrary represented binary index are polynomial in polynomial-code length plus index bit length. Both exact branches agree where applicable by standard true algebra, inherited in the ambient elementary model. General nonlinear compressed coefficient burden deliberately not removed. See E954 for full certificate syntax and genuine lower/total equation formulations.

Now build actual elementary length-initial model, retaining the approximant **period data as well as its equation**. In genuine standard expanded arithmetic add one framed package C0 containing q, the full period labels v, D,N and literal G of §2, satisfying the actual elementary polynomial construction checks. Require its literal length L unbounded; L=O_m(q+1) for the standard packages (all coefficients charged). Require for every ordinary fixed e that actual target A and actual approximant interleaving A_q,v agree on every unary index n≤(L+2)^e. This is a standard first-order assertion about their fixed genuine bit functions. In the ultra-slope variant additionally require every binary index of bit length≤(L+2)^e. Every finite family of these requirements holds in standard arithmetic by §2 and E945, so compactness gives one such package in an elementary extension N.

Take the Z800/Z820 canonical length-initial cut retaining all words of length≤(L+2)^e for some ordinary e, and corresponding length parameters and actual polynomial-output functions, using the genuine joint expansion prescribed in those results. It models the stated covered bounded-arithmetic levels, separately genuine two-sorted TV⁰ and flat PV₁ representations. This is not a theorem about arbitrary noninitial models.

* **Upper degree m**: P=G is retained, literal nonzero, actual Y-degree m. On every retained unary index actual complete coefficient checks of G(X,A) are retained and give zero, since agreement with its periodic interleaving covers all indices used. In the ultra variant every retained binary index has actual Frobenius-special coefficient certificate at G, also zero. Thus the model satisfies a genuine equation with all represented coefficient checks correct, not merely vacuous absence of a counterexample. This polynomial does not encode a candidate machine's diagonal error.
* **No lower degree**: Let arbitrary represented nonzero C of Y-degree r<m and X-degree h be given in cut. The actual dense h is bounded by retained literal size; q is retained explicitly. The uniform standard finite-error theorem §3 on ALL q,v,C transfers to N for these actual nonstandard descriptions, yielding some genuine nonzero coefficient of C(X,A_q,v) at index n≤BOUND(h,q,m). This ordinary bound is polynomial in retained h,q; n and each actual coefficient check on the actual prefix (size fixed polynomial in h,q and respective literal descriptions) are retained. Target A agrees on every such prefix index by compactness. Hence actual coefficient of C(X,A) at that n is nonzero; its full ordinary truncated certificate is retained. For compressed binary syntax the very same small actual n can be binary encoded and the general supplied Cauchy-array checker uses this genuine polynomial-sized unary prefix certificate. Thus there is no actual lower-degree relation with all represented coefficients zero; indeed every lower-degree nonzero polynomial has a represented checked mismatch.

Therefore the cut has **exact algebraic degree m** in this explicit finite-polynomial/coefficient-certificate sense: a genuine nonzero degree-m equation with every represented coefficient checked zero, and supplied nonzero coefficient witness against every nonzero polynomial of lower degree. Standard structure is transcendental by §1, so the supplied coefficient transcendence lower and negation of genuine all-index algebraic equation are both standard true and false in this canonical model, for the specified sound theories. For each separately standard p and k we obtain a distinct fixed explicit sequence with exact modeled degree p^k. UHD binary and unary variants of the same ultra target have the joint profiles. No hidden claim of arbitrary binary nonlinear coefficient totality, arbitrary sparse binary polynomial degrees, or independence of every formal expression.

## 5. Preserved infinite rank and nonrationality: actual finite minor bound

The degree profile has more content than mere algebraicity nonproof. In this same opposite model, no rational relation exists (m≥2, §4). To check exact E945 stationary representation and Hankel-rank statements rather than rely on an undocumented internal formal equivalence, derive actual standard bounds relative to the visible period q.

For any explicit d-dimensional F_p linear representation C=(u,M,v) of a unary word, its coefficient series is rational u(I−XM)^(-1)v=P0/Q, with Q=det(I−XM), Q(0)=1, deg Q≤d, deg P0≤d−1 by actual finite adjugate formula. This applies to the arbitrary standard candidate C; its literal finite P0,Q exist with genuine polynomial field-arithmetic certificates. Suppose its coefficients agreed with approximant A_q,v through index BOUND(d,q,m). Then the literal degree-one relation QY−P0 would have every coefficient of Q A_q,v−P0 zero through that index (multiplication uses only known initial coefficients). But §3 gives some nonzero coefficient within this bound because 1<m and degree in X≤d. Contradiction. Hence actual discrepancy of ANY d-state candidate at n≤BOUND(d,q,m) (can use the more precise r=1 bound, not needed).

The uniform standard statement transfers to N. Given any retained actual candidate matrix, d and visible q are retained, discrepancy index and actual unary contraction and target certificates polynomial in their size are retained; target agreement with A_q,v on that prefix ensures genuine error. Both actual NoRep_wit and ¬TotRep in E945 remain true in this cut, even binary-index versions via actual fast squaring.

Likewise every actual approximant A_q,v has full-rank (d+1) Hankel minor within a bounded visible index range. Suppose its first d+1 rows, columns 0,…,L0 with L0=BOUND(d,q,m), were dependent. A nonzero relation with highest nonzero row index r≤d gives forward recurrence for coefficients a_{i+r}, every i≤L0. For r≥1 the actual companion representation of dimension r with first r values realizes a sequence agreeing with A_q,v through L0+r (standard finite induction); this contradicts the uniform mismatch bound for dimension r. If r=0, the zero sequence (one-dimensional zero representation, d≥1) agrees through L0, also contradiction. Therefore those d+1 rows are independent and some d+1 selected columns in 0,…,L0 give genuine invertible minor; actual inverse and target prefix checks have polynomial size in visible d,q and labels. The same bounded-witness statement transfers to N and is retained in cut. Target A agrees with A_q,v on all involved indices ≤L0+d, so these are true retained actual Hankel witnesses for A. Thus InfRank as precisely defined E945 is TRUE in this same model for every retained d; compressed-column version also has these polynomial-size unary indices available in binary. We are not claiming a theorem about CP/border rank, arbitrary site-varying MPS or general algebraic tensor varieties.

This gives a genuine **algebraic-degree hierarchy of opposite profiles**, each with unbounded visible Hankel rank, not merely many variations of a rational sequence. It extends E954's degree-two profile with a uniform actual norm determinant bound and fixed p-power Frobenius checker. No claim about a common single target with models of all p-power degrees, or arbitrary non-p-power modeled degree.

## 6. Standard context and finite model limitations

The elementary sparse series is the familiar generalized Artin–Schreier equation U^(p^k)−U=f(X) from positive-characteristic function field theory; the exact irreducibility here is proved by the explicit reciprocal Eisenstein polynomial and does not assume that arbitrary additive polynomials are irreducible. The norm-matrix construction is classical finite extension linear algebra (literal adjugate supplies certificate), not a new norm theorem. Christol's primary theorem already characterizes the automaticity/algebraicity connection; E954 gave the direct irrational-frequency and degree-two Thue–Morse case. Literature on Artin–Schreier function fields and automatic coefficient sequences is extensive; the specific new mathematical use is the lower-degree valuation horizon transfer for the interleaved fixed rotation/sparse series, with all actual certificates and a canonical nonstandard exact-degree profile. Primary Christol reference in §1; see also Allouche, [Sur la transcendance de la série formelle Pi](https://www.numdam.org/item/?id=JTNB_1990__2_1_103_0) for standard use of Christol in finite-characteristic series transcendence. Searches for this particular bounded-arithmetic independence construction have not established novelty; no broad priority clearance or Lean mechanization.

All degrees m=p^k are fixed ordinary constants, so the norm dimension, Frobenius exponent, checker polynomial constants and field arithmetic are fixed in each theorem. No free internal p or k across one uniform clock, no claim of degree profile over arbitrary fields. Dense polynomial degrees and matrix dimensions are actual charged literal sizes; different compressed polynomial encodings require independent proof. We have given genuine standard truth and opposite authentic model coefficient equations, not syntactic formalization equivalence across all imaginable expressions. Conventional P≠NP independence remains a distinct unresolved problem.

**Finite exact controls.** [experiments/asdegree963.py](../../experiments/asdegree963.py) PASS across (p,m)=(2,2),(2,4),(2,8),(3,3),(3,9),(5,5): 54 literal polynomial multiplication matrices, exact nonzero Bareiss determinants, adjugate-column identities L_B w=det(L_B)e₀, valuation-bound checks and direct actual lower-degree candidate coefficient witnesses; 1,262 exact coefficients of the literal degree-m equations on genuine classical rotation horizons using actual target and periodic-approximant labels; 48 compressed binary Frobenius coefficient evaluations including actual decimal-ultra indices up to 10,001 bits without materializing enormous next denominators. The norm fixtures use arbitrary genuine finite period-label vectors and random lower-Y-degree polynomials, construct actual truncations, and verify the first nonzero coefficient of C(A_j) matches the bound derived from the polynomial norm. Field arithmetic integer modulo p, no floating-point approximation. These are finite certificates/fixtures, not proof of standard irreducibility or validation of compactness by enumeration.

**Fixed finite coefficient-field extensions.** The same degree profile works separately over any fixed finite extension E=F_{p^ℓ} of F_p, using literal fixed coordinate encoding and multiplication table for E. Standard A is transcendental over E(X): otherwise algebraicity descends by transitivity along the finite constant extension E(X)/F_p(X), contradicting Christol over F_p. The reciprocal Eisenstein proof works verbatim in E[t], hence the actual quotient field used for the norm still has dimension m over E(X), even when E contains some or all Artin–Schreier conjugate constants. Multiplication matrix, determinant, adjugate, total-degree reduction and valuation argument hold over E[X], with identical bounds. The target coefficients remain 0/1 in the prime subfield, so a_i^m=a_i still holds even if arbitrary E-valued coefficient weights in polynomials need not satisfy c^m=c. The Frobenius-sparse checker uses these actual target bits and arbitrary literal E field coefficients; no erroneous Frobenius identity on all E coefficients is assumed. All fixed finite field coordinates have constant size. Thus exact degree m persists over each such separately fixed finite extension in the corresponding canonical model, not a quantification over arbitrary field structures.

Additional controls in the same script passed 96 actual invertible Hankel minors using columns within the explicit norm-derived finite bound and literal two-sided field inverse certificates, and 288 actual finite-dimensional F_p linear-state approximant mismatch runs within that bound. Fields/degree pairs were the same six fixed instances above. This tests the preserved-rank finite witness construction separately from the algebraic equation certificates.

**One common model for the whole separately fixed degree family.** The degree-specific constructions need not use different nonstandard periods. Choose instead the designated common package (q,v) of actual period label bits alone, fixing its literal length L and imposing agreement of the periodic base slope word with s on every standard polynomial-in-L unary horizon (and every binary bit-length horizon in the ultra variant), exactly the E945 compactness argument. The expanded language includes all separately fixed genuine FP functions for p,k and all ordinary fixed finite bounded levels under the canonical joint construction. For each standard fixed pair p,k, the actual polynomial-output generator from (q,v) forms D,N and G_m in the cut (size O_m(q)); no need to pack an infinite list of equations into one string. Actual target/approximant agreement for A_m at every retained index follows from the base agreement at the quotient floor(n/m), while the sparse residue and other residues agree identically. The same norm bound for each fixed m transfers using this same q and guarantees every lower-degree candidate's retained coefficient witness. Thus a SINGLE common cut for the classical unary family, or the ultra joint unary/binary family, simultaneously realizes exact degree m and infinite Hankel rank for every separately standard fixed pair p,k (and separately fixed finite coefficient extensions). In the standard structure every member of this family is transcendental. This is a common model for a countable family of fixed series and formulas, NOT a claim that a single series has distinct exact modeled degrees in that model, nor an axiom uniformly quantifying over all internal m.
