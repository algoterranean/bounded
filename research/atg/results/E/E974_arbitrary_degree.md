# E974 — Every fixed algebraic degree via a genuine Catalan/Cartier–rotation construction

## Results (beyond E963)

Fix ANY standard prime p and ANY standard integer m≥2, not necessarily a power of p. There is a fixed explicit standard transcendental formal series over F_p(X) whose genuine opposite model of bounded arithmetic has **exact algebraic degree m**, while preserving unbounded Hankel rank and absence of a stationary finite-dimensional linear representation. Unlike E963's sparse p-power Artin–Schreier choice, the algebraic component here is the natural generalized Catalan leaf-count series of ordered full m-ary trees. It has an explicit finite Cartier coefficient algorithm. Both the classical unary-index and ultra-Liouville binary-index variants are covered; the latter uses a genuine rational-diagonal coefficient certificate, not a false extension of Frobenius to arbitrary exponent powers.

Stronger binary result: with a supplied valid exact rational-slope approximation certificate (including explicit finite period labels), one can evaluate ANY coefficient of ANY literal dense polynomial in this algebraic/rotation interleaved series through that certified agreement horizon, in time polynomial in the actual supplied certificate, polynomial dimensions and BINARY index length. The approximation package is retained in the canonical ultra-slope cut and works on every retained index, so this cut has actual coefficient certificate totality even for nonlinear equations, while a nonzero degree-m equation and an actual lower-degree error on every lower-degree candidate remain. No claim of FP indexed coefficients absent this supplied approximation resource, no claim about arbitrary series, standard P vs NP, or exact field-degree model over arbitrary compressed encodings. These are separate fixed p,m formulas (one can share the base-period cut across them).

## 1. Natural fixed Catalan leaf series and an explicit binary coefficient evaluator

Work over F_p. Let T=T_m be the unique formal series with constant0 satisfying

    T = X + T^m,     m≥2.

Coefficient recursion is well-founded: in T^m, a term of degree n uses only positive indices each <n (constant0, m≥2). Over integers the recurrence counts ordered full m-ary rooted trees by number of leaves, hence is a classical Fuss–Catalan (leaf rather than internal-node index) series. Reduce coefficients mod p. No manufactured diagonal sequence. For p-power m, Frobenius specializes this to E963's sparse series; for other m it supplies a genuinely different natural component.

For binary index evaluation we need an actual algorithm, not a bare existence application of Christol. Write Q(Z,Y)=1−Z−Y^(m−1). For r=1,…,m−1 let

    R_r(Z,Y)=Y^r(1−m Y^(m−1))/Q(Z,Y).

Then the ordinary bivariate diagonal (take coefficients [Z^nY^n]) of R_r is T(X)^r. For r=0 use R_0=1. This is a direct special case of Furstenberg's rational diagonal identity; here is an independent exact integer-series verification. Expand at Z=0:

    [Z^n] R_r = Y^r(1−m Y^(m−1)) (1−Y^(m−1))^(−n−1).

The diagonal is zero unless n=r+(m−1)j, j≥0. In the latter case it equals
binom(n+j,j)−m binom(n+j−1,j−1) = (r/n) binom(n+j−1,j), with binom(...,−1)=0. Ordinary Lagrange inversion for T=X/(1−T^(m−1)) gives exactly this integer coefficient for T^r; n=0 handled by constant0. Thus the division by n is only an integer proof identity, never performed modulo p. The rational-diagonal formula itself works directly over F_p, even when p divides n or r. Prior: Furstenberg 1967, rational diagonal for formal simple roots; see Adamczewski–Bell, [Diagonalization and rationalization of algebraic Laurent series](https://adamczewski.perso.math.cnrs.fr/Diagonales.pdf), §3, for the classical identity. Our explicit constant-size formula is a tree-series case.

For any rational bivariate formal function R=B/Q with Q(0,0)=1 over F_p, define section Λ_{a,b} selecting coefficients with exponents simultaneous residues a,b mod p and dividing the remaining exponents by p. Frobenius gives exact update

    Λ_{a,b}(B/Q) = Λ_{a,b}(B Q^(p−1))/Q.

Proof: Q^p=Q(Z^p,Y^p); factor the latter inverse out of the selected series and extract. If numerator has coordinatewise degrees bounded by max of initial numerator and denominator degrees, the updated numerator does too: multiply adds (p−1) denominator degrees, then dividing exponents by p preserves each bound. To obtain [Z^nY^n], read base-p digits of n least-significant first, apply Λ_{digit,digit}, finally take numerator constant coefficient (denominator unit constant1). This is literal polynomial arithmetic of bounded degree for T^r (constant-size coefficients for fixed p,m), with linear number of digit steps; binary-to-base-p conversion FP. More generally the evaluator is polynomial in actual dense bivariate numerator/denominator sizes and binary index length for fixed p; each step multiplies by fixed power Q^(p−1), selects explicit coefficients, keeps polynomial rectangle size. No uncharged query to an algebraic real or huge prefix. This is the usual Cartier rational-diagonal mechanism; see [Adamczewski et al., A note on Christol's theorem, pp.4–5](https://adamczewski.perso.math.cnrs.fr/Note_On_Christol.pdf).

In particular t_n=[X^n]T is actual fixed binary FP via R_1. This is stronger than merely citing existence of some unspecified automaton for T. We can use literal coefficient-computation records or the corresponding fixed genuine polynomial-time functions in the canonical ambient expansion. No internal proof of general Lagrange/Christol required for the length-initial model.

## 2. Standard transcendental interleaving and exact degree m algebraic component

Let s_n be E945's Liouville-slope mechanical word (classical or ultra slope). It is bit-valued, actual binary FP via capped rational floor check, and has irrational limiting mean α, so not p-automatic. The elementary rational-mean lemma (E954) uses initial-row times rational stochastic transition average M^k times output labels on [0,p^k), then Abel mean (1−z)e(I−zM)^−1b, finite rational limit as z→1; no unknown automatic-frequency hypothesis.

Define A(X)=S(X^p)+X T(X^p): actual coefficient at pn is s_n, at pn+1 is t_n, other residues zero. No ambiguity for p=2. This interleaving of two classical defined words is explicit and binary FP. The mean of A need not be needed (t_n not necessarily bits). If A were p-automatic, its subsequence at pn would be p-automatic: for MSD DFAO feed canonical digits of n followed by digit0, or adjust each final output by the 0-transition; n=0 is the elementary single exception. This subsequence equals s_n, contradiction. Christol's theorem (Christol–Kamae–Mendès France–Rauzy, BSMF 108 (1980), Theorem1 [primary article](https://www.numdam.org/item/BSMF_1980__108__401_0/)) gives **standard transcendence of A over F_p(X)**. This avoids any unjustified claim about Catalan coefficients' real densities.

Now K=F_p(X). Minimal polynomial of T is Y^m−Y+X: reciprocal y→1/z and t=1/X gives z^m−t z^(m−1)+t, Eisenstein at t in F_p[t]. Therefore irreducible degree m for every m≥2, including p|m. It is separable since derivative mY^(m−1)−1 is not the zero polynomial (irreducibility then implies separability). Set U=T(X^p)=T^p. K(U)⊆K(T); extension K(T)/K(U) is purely inseparable (T is a pth root of U) and also separable (minimal polynomial over intermediate field divides a separable polynomial over K), so it is trivial. Hence U has degree EXACTLY m over K, satisfies irreducible monic

    J(X,U)=U^m−U+X^p=0.

This works equally over each fixed finite extension of F_p by the same reciprocal Eisenstein and separability argument. It does NOT say all roots of J differ by constants when m not a p-power.

## 3. Actual periodic approximants and literal degree-m equation

Let V(X) list the actual q-period rational mechanical bits v_0,…,v_(q−1) of E945's slope approximant p_j/q_j (write q=q_j). Set D(X)=1−X^(p q), N(X)=V(X^p), and the genuine algebraic approximant

    A_j=N/D + X U.

Its coefficients are the interleaving with the periodic approximation of s (all period labels literal) and actual T, other residues zero. No candidate machine diagonal. The target A agrees with A_j through p(H_j+1)−1, with H_j from E945. The nonzero dense degree-m polynomial

    G_j(X,Y)=(DY−N)^m−(XD)^(m−1)(DY−N)+X^p(XD)^m

satisfies actual G_j(X,A_j)=0 by multiplying J(X,U) by (XD)^m. Leading Y^m coefficient is D^m≠0. All X-degrees O_{p,m}(q), dense polynomial code and explicit period list O_{p,m}(q), unbounded. Consequently every actual coefficient of G_j(X,A) through the stated agreement horizon is zero by exact Cauchy locality. For classical α, these unary horizons exceed every fixed polynomial in retained package length; for ultra α*, binary index length horizon exceeds every such polynomial as well (E945's capped integer comparison). For arbitrary m binomial terms are NOT presumed to collapse to Frobenius exponents. We will use genuine binary coefficient certificates in §5 rather than a false p-power shortcut.

## 4. Actual norm determinant gives uniform lower-degree error; preserved infinite rank

Consider ANY literal nonzero P(X,Y), X-degree h, Y-degree r<m. With actual D,N,q above,

    B(X,Z)=D^r P(X,N/D+XZ) ∈ F_p[X,Z]

is nonzero of Z-degree r (invertible affine substitution over K). Since U degree m, B(X,U)≠0. Charge weight1 to X, weight p to Z. Then weighted degree ≤β=h+r(p q+p+1), from deg D=pq, deg N≤pq, weight of XDZ=pq+1+p. Reduction by monic J=Z^m−Z+X^p (rule Z^m=Z−X^p) never increases weighted degree: RHS weight p≤mp. Every application strictly lowers Z-exponent. This weighted bound is required when p>m; do not use E963's plain total-degree estimate in that case.

Build literal m×m multiplication matrix L_B(X) whose column j is the actual polynomial remainder of B Z^j modulo J in basis 1,Z,…,Z^(m−1). Each entry has X-degree≤β+p(m−1). In the field K[Z]/J multiplication by B is invertible, hence actual polynomial norm F=det L_B is nonzero with

    deg F ≤ m[ h+r(pq+p+1)+p(m−1) ].

Let w=adj(L_B)e0, interpreted as polynomial W(X,Z) of Z-degree<m. The actual identity L_B w=det(L_B)e0 gives B W congruent F modulo J. Substitute genuine U∈F_p[[X]]: B(X,U)W(X,U)=F(X). Both factors have nonnegative X-valuation; D(0)=1. Hence

    ord_X P(X,A_j)=ord_X B(X,U) ≤ deg F
       ≤ BOUND(h,q):=m[h+(m−1)(pq+p+1)+p(m−1)].

Thus EVERY literal lower-Y-degree candidate has a genuine nonzero coefficient at an actual index O_{p,m}(h+q). All determinant/adjugate polynomials and actual truncated coefficient computation to this bound have polynomial size in literal q,h. This is an external uniform standard finite witness theorem (true for any literal rational period vector); no assumption bare PV₁ internally proves Eisenstein or the general norm theorem. Transfer of this actual finite bound is sufficient. We charge fixed matrix m, all q labels, h and r declared dense polynomial dimensions.

For any candidate d-dimensional linear representation, its value series has rational form P0/Q with deg≤d,Q(0)=1 by adjugate formula. A linear relation QY−P0 has r=1<m, so if representation agrees with A_j through BOUND(d,q) all those relation coefficients vanish, contradiction. This yields an actual mismatch within visible polynomial length in d,q. Likewise if first d+1 literal Hankel rows on columns 0,…,BOUND(d,q) are dependent, their highest nonzero index r'≤d relation constructs a companion linear-recurrence representation of order≤d matching prefix through BOUND(d,q)+r'. This contradicts the same matrix mismatch bound (r'=0 means zero representation; d≥1). Thus genuine invertible minor in that finite Hankel rectangle with all selected coefficient and inverse witnesses polynomial in d,q. These are ordinary finite-field rank (order-two Hankel) statements, not CP or tensor border rank.

## 5. Complete exact binary coefficient certificate using rational approximation and diagonal arithmetic

Unary case needs only E954's actual truncated Cauchy certificate: all target coefficient checks through supplied n, powers Y-degree rows, actual field products and sums. Complete polynomial size in actual unary length n and dense P description. In a canonical cut all retained unary n have genuine coefficient checks.

**For arbitrary m, the ultra binary case can be handled without a special zero-equation-only branch.** Define an alternative genuine supplied coefficient verifier; its inputs are literal arbitrary dense P, binary index n, and an explicit adequate rational-slope approximant (actual denominator q, numerator a, entire period-label vector, plus approximation history). It has two sound branches: general fully supplied truncation (possibly huge), or the following exact diagonal branch.

**Prefix equality certificate.** Check actual classical or ultra decimal rational-approximation history by local exact integer tests: start (e_1,q_1,a_1)=(1,10,1); update e by (j+1)e or 10^q respectively, q_next=10^e_next, a_next=a(q_next/q)+1. Use capped powers at supplied proposed integers+1 to compare candidate huge powers without producing an integer exceeding given supplied record budget; verify all supplied actual steps and bit fields. Check final q equals actual number of period labels and each of its q labels is the literal rational floor increment floor((i+1)a/q)−floor(i a/q). Verify q_next>2(n+1)q by E945's genuine capped comparator at binary index n (no materializing q_next when comparison positive), with actual comparator record. The standard strict tail bound guarantees agreement of the base rotation s on every index ≤n, hence agreement of A with its interleaved A_j through n. The witness certificate is a direct arithmetic test against a known explicit sequence, not an unverified universal agreement claim. History size polynomial in literal q (each earlier q≤q, each earlier exponent smaller, at most O(log q) stages), and checking all q labels polynomial in supplied period length. Target A_j includes actual T values exactly, not periodic replacement of T.

**Actual arbitrary polynomial coefficient arithmetic at the certified approximation.** For given P(X,Y) with dense declared Y-degree d, form B=D^d P(X,N/D+X Z), and reduce modulo monic J=Z^m−Z+X^p to literal polynomial sum Σ_{r<m} B_r(X) Z^r. This is actual polynomial multiplication, powers of literal N,D, and monic reduction; weights from §4 bound all degrees by poly(h,d,q) even for d arbitrarily large (m,p fixed). Thus

    P(X,A_j) = Σ_{r<m} B_r(X) U(X)^r / D(X)^d.

Using §1 and U=T(X^p), U^r is the diagonal of R_r(Z^p,Y^p); r=0 uses 1. Multiplication of a series diagonal by any univariate power series W(X) is the diagonal of multiplying the original bivariate rational function by W(ZY): matching exponents are shifted equally, so the usual Cauchy convolution on the diagonal is exact. Therefore the desired coefficient is diagonal coefficient n of the actual rational function

    [ Σ_{r<m} B_r(ZY) R_r(Z^p,Y^p) ] / D(ZY)^d.

Combine under literal common denominator Q(Z^p,Y^p) D(ZY)^d, unit constant1, with numerator coefficients constructed by actual polynomial arithmetic. The declared bidegrees, arrays and construction are polynomial in literal q,h,d. Apply the honest binary-index Cartier evaluator of §1 to this supplied numerator/denominator: each base-p digit multiplies by a fixed p−1 denominator power, retains selected residue coefficients and divides exponents, maintaining polynomial array size by the degree bound. Final constant coefficient is exactly [X^n]P(X,A_j), hence by the prefix equality certificate exactly [X^n]P(X,A). A certificate lists actual construction coefficients, reductions, digit iteration numerators and final bit/field value; checking costs polynomial in the actual supplied descriptions/certificate and binary index length. There is no exponential implicit convolution product or symbolic zero guess. This is a genuine finite coefficient computation with a certified approximation resource. It works for EVERY dense literal P, including arbitrary non-Frobenius Y powers, unlike E963's sparse upper branch.

Standard both branches sound and agree on valid certificates; actual standard general prefix computation always exists. The alternative diagonal certificate may require explicit q labels far larger than binary n length in ordinary standard computation, so not an unconditional binary-FP algorithm on P,n alone. The exact prefix test is essential and stated as part of the checker language, not claimed as automatic evaluation in any model. In the canonical ultra cut below a single retained designated rational approximation package passes the prefix equality test for each retained binary index; hence it supplies actual certificates for **each represented P,n**, even nonlinear. This is not a full array of all coefficients through an exponentially large binary n: genuine single coefficient evaluation, polynomial in supplied retained approximation and input description.

## 6. Genuine common canonical model and exact modeled degree for all fixed m

In joint actual standard expansion designate one approximation package including classical/ultra decimal history and literal q-period labels, length L≥q, polynomial in q. Require for every standard fixed C that the actual rational prefix inequality (as in §5) holds at all unary n≤(L+2)^C; in ultra version also all binary n of length≤(L+2)^C. Every finite family realized by standard Liouville approximants E945 (classical H_j>q^C, ultra log H_j>q^C even accounting for package polynomial). Compactness gives nonstandard package in elementary N. Retain actual length-initial polynomial cut I over its literal L with the genuine joint fixed polynomial-output expansions as Z800/Z820/E945. This gives PV₁, TV⁰ separately and stipulated finite bounded hierarchy model coverage. We use the true standard coefficient-checking and finite norm error assertions by elementary transfer, not presumed internal Eisenstein/Christol proofs.

For every separately fixed p,m, actual polynomial-output generator builds G on retained period; target agreement covers all retained unary indices and (ultra) all binary indices. The true degree-m equation has actual zero coefficient checker at EVERY retained index: unary full truncated Cauchy arithmetic; ultra binary §5 exact diagonal certificate which also works for arbitrary nonlinear represented polynomials and all retained indices. The retained rational approximation test actually passes there by construction, and certificate size polynomial in retained q,h,d,index length; no missing coefficient for represented binary inputs of this checker.

Every represented nonzero P of Y-degree<m has actual nonzero coefficient at numeric index≤BOUND(h,q) of §4 by uniform standard theorem transferred to N. Bound polynomial in retained literal sizes, hence target agreement holds through that index and genuine coefficient certificate (full Cauchy or diagonal) retained. Thus exact modeled degree m: nonzero equation of actual degree m, no lower-degree equation with all coefficients zero; lower-degree mismatches genuine. Standard A transcendental (§2). The actual coefficient-transcendence lower and negation of genuine all-index polynomial equation totality therefore unconditionally independent in these sound covered theories, for unary ordinary formula and ultra binary exact certificate formula. We do not assert equivalence of all conceivable coefficient-checking syntaxes.

Every represented d-dimensional stationary finite-field matrix representation has genuine mismatch at visible bound by §4, and every d has actual invertible (d+1)-minor of the Hankel matrix of target through visible bound. Thus unbounded Hankel rank true alongside algebraicity in this model. Standard both are true together with transcendence; the model algebraic degree m profile is a genuine stronger separation than rational-model obstruction. All separately fixed (p,m) can use the SAME retained base approximation and period labels; actual generators and fixed bit algorithms countably many in the actual standard expansion. This is one joint family of individually fixed series each of modeled degree m, not a single series with several exact degrees or a variable internal m assertion.

## 7. Prior scope and limits

Standard Fuss–Catalan tree enumeration and the rational diagonal method are classical; [Christol et al. primary theorem](https://www.numdam.org/item/BSMF_1980__108__401_0/) and Furstenberg rational diagonal/Cartier proofs cited in §1. Rowland–Yassawi, *Automatic congruences for diagonals of rational functions* (2015), develops actual Cartier-based automata computation, not this bounded-arithmetic model construction. E963 already treated p-powers via sparse Artin–Schreier series and norm bound; the genuinely extra ingredient here is the Catalan component degree arbitrary m, separability-based p-index interleaving, weighted rather than plain degree reduction when p>m, and exact rational-diagonal coefficient computation on supplied checked approximants for general nonlinear polynomials. No generic binary-FP coefficient computation without supplied period resource, no arbitrary compressed-degree encoding, no claim all fields or every irrational slope. Closest standard formal-power-series and diagonal proof sources are known; no exact prior model theorem located by this focused search, no novelty guarantee or Lean claim. Conventional SAT/P≠NP independence remains separate.

**Exact finite controls.** [experiments/catalan974.py](../../experiments/catalan974.py) PASS on actual non-p-power pairs (p,m)=(2,3),(2,5),(3,2),(3,4),(3,6),(5,3): 1,360 finite T^r Cartier diagonal coefficients against independent exact integer Lagrange/Catalan binomial values (integer division before reduction, no division mod p); 24 actual weighted-norm determinant/adjugate polynomial identities with genuine nonzero candidate coefficient witnesses; 1,098 arbitrary nonlinear polynomial coefficient evaluations via literal monic reduction and rational-diagonal Cartier arithmetic cross-checked against ordinary truncated convolution of independently generated interleaved prefixes, including candidate Y-degrees above m. The norm cases test p>m as well as p<m, and p dividing m in (3,6). These are finite genuine integer/field calculations, not validation of compactness or general asymptotic claims.
