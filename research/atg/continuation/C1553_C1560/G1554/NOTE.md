# G1554 — Free truth-control reduction and actual conditional replay factories

ROOT1551 allows the factory to choose an explicit *hypothetical* SAT truth pattern of independent arbitrary input keys, rather than compute their true SAT truth. This changes the feedback feasibility problem: extra Boolean variables can be chosen jointly with the native code mask, and the resulting affine degrees of freedom can cancel feedback obstructions. We derive exact reduction and source criterion, including an actual arithmetic normalization important at prime 2. No arbitrary ordinary E proof yet yields the required guarded source certificates or strict A1 budget.

## 1. Actual guarded conditional source interface

Fix a finite putative ordinary E collapse P and arbitrary independent raw legal SAT inputs X_1,...,X_k. Let b∈F2^k be an explicit prospective membership vector (not computed by SAT oracle). Choose a genuine actual native classifier family e(X,m,b), literal degree u(X,m,b), with m∈F2^q an actual q-class verdict mask and public parameters allowed. The code and real record generation are fixed BEFORE hypothetical YES assignments to X_i; all effects of code/degree/full native history visible to the source must be included in the genuine class source checks. Require a sound conditional replay certificate template, verifiable in polynomial time by the fixed checker of ROOT1551, with the following concrete source interface:

For each class i and every actual required occurrence under a preceding valid actual replay, the actual raw key has a verified positive-composition constructor from the X_i, true/false raw constants, with controls given by actual old public data and earlier native/semantic source values. This can be a tagged monotone Boolean circuit (G1523), an actual controlled selector/renaming/padding constructor (D1539), or a finite lattice endpoint scheme with the same necessary/sufficient value under b. The conditional template supplies actual witnessed maps, not merely a claimed equality of SAT bits:
- if the Boolean composition at formal b is true, a genuine witness can be constructed using only actual hypothetical witnesses of X_j with b_j=1, plus actual permitted earlier data;
- if the composition is false, any genuine witness of the raw key projects to a genuine witness of at least one X_j with b_j=0, or produces a witness of raw contradiction.

These maps are mechanically obtained for a known actual positive composition: AND uses/converts all conjunct witnesses; OR selects a known true child under b for lifting, and projects a raw witness to its actually chosen child for the negative direction. Genuine Tseitin and padding variables filled by exact gate operations; all b-dependent masking is public and checked. A false empty composition is raw contradiction; true empty composition is raw tautology. Nonstandardly many leaves not needed here; one standard polynomial-size explicit composition tree suffices, and a circuit can instead use G1523's actual guarded-sharing compiler. A claimed semantic table without checked raw constructor/witness maps is insufficient.

The actual composition status under b at required occurrences of the same class must agree with a public computable T_i(X,m,b), uniformly over the allowed previous conditional replay (not just some unverified choice of earlier YES bits). Verify actual complete-pair s coherence including repeated raw keys of a class and off-obligation calls; genuine first-terminal run for the code's own class verdict and exact native record available. Syntactic constructor identities and guarded replay induction may discharge this interface without knowing actual X witnesses. No condition relying on the desired current/future Q is allowed. One can use any fixed sound proof system with FP proof checking to verify the finite conditional template; source maps must be uniform in the hypothetical positive X witness variables.

If m=T(X,m,b), this interface yields a certificate for
    c(X)=b ==> exists e,u,zeta Pass_P(e,u,zeta).
Proof under hypothetical antecedent: choose the finitely many genuine X_j witnesses for positive bits. Chronologically replay actual required source calls for the selected single code using uniform sections, genuine records and complete-pair coherence. A NO query cannot be upgraded by any actual witness, by negative projection to false X_j or contradiction. All old operations retain actual values. Conditional induction on the fixed finite source supplies one coherent Pass_P. The proof's template is independent of any actual choice of hypothetical X witnesses. In particular the code may openly contain b, but it cannot contain the hypothetical X witnesses. If source observes that b in the code, its effects belong to T itself.

This interface is more restrictive than arbitrary proof syntax, but makes soundness explicit. It does not force any equality between the computed b and actual c(X). Under P≠NP, a polynomial factory accepted for all independent X contradicts collapse by ROOT1551. Our feasibility criterion seeks ANY compatible (m,b), not a compatible m for EVERY b, nor the true b.

## 2. Exact augmented affine feedback reduction

Write z=(m,b)∈F2^N with N=q+k. Assume the actual symbolic status equations (m_i+T_i(X,m,b)=0) admit a verified public circuit decomposition
    A z = c+B phi(C z)                                   (1)
over F2, where A has q rows, C has t rows, B has q rows, and phi is an arbitrary genuine public nonlinear source circuit on t bits (its output width matches columns of B). Matrices and c may depend on actual X via fixed FP preprocessing, but the identity must be certified for every represented z and all allowable preceding conditional data. These are actual SAT composition statuses by §1, not checker bits of an unrelated candidate formula. If some statuses depend on actual unknown X witness data beyond b and permitted uniform guards, this decomposition is not established.

Let M=[A;C] and let L=(L_A,L_C) be a full row basis of its left nullspace. For syndrome y∈F2^t define
    R(y)=L_A(c+B phi(y))+L_C y.
The following are exactly equivalent:
  (a) z solves (1) with Cz=y;
  (b) R(y)=0.
Indeed (a) is the linear system Mz=(c+B phi(y),y), solvable exactly when its right side lies in im M=ker L. Gaussian elimination computes a canonical affine lift z(y) on the set of compatible syndromes, without evaluating SAT. Conversely every full solution projects to a compatible y. Choose any fixed convention for free coordinates, such as zero in echelon form, BEFORE any actual X witnesses are supplied. Thus one residual solution gives one actual code mask and one explicit conditional SAT truth pattern. The algorithm works with varying rank after computing the actual public matrices.

**Full augmented rank sufficient theorem:** if M has full row rank q+t, every y is compatible, so evaluate phi at y=0 and solve one linear system. This is an unconditional feasibility result on the proven source interface, even when the mask's own feedback is cyclic and negative and phi highly nonlinear. No signed budget or search oracle required. In particular a mask-only system can be inconsistent for some b; its repair by choosing b is sufficient for ROOT1551 even when no unconditional code is exhibited. This is a new use of the free truth bits; the earlier Z1547 theorem fixes the ambient prototype valuation and analyzes only m.

If t≤C0 log_2(M_input+2), enumerate syndromes and recover a solution when one exists; this does not itself guarantee existence. If residual has an independently proved true strict A1 budget uniform on arbitrary X, Z1541 ensures a nonzero modular success coefficient; G1546 can synthesize exact modular transfers for the genuine residual gate source (when actual affine update / moving control / readout hypotheses are certified), and ROOT1551.2 gives scalar contraction and polynomial conditional decoding. Reconstruct canonical z(y) and verify actual template. No need construct signed placed tensors on the full mask+truth-pattern space or find a conditional witness before verifying the residual budget.

## 3. Smaller exact quotient when only nonlinear observations matter

Suppose A has full row rank, choose a right inverse K, kernel basis N0, and let W=im(CN0). Let pi:F2^t→F2^r have kernel W, r=t-rank(CN0). The condition Az=c+B phi(y) gives
    z=K(c+B phi(y))+N0 u.
Consequently compatibility is exactly
    pi y = pi C K(c+B phi(y)).                             (2)
This does not require K to be inverse or imply that phi factors through pi.

If the actual source identity proves
    pi C K B phi(y+w)=pi C K B phi(y) for every w∈W,         (3)
then the compatibility equation descends to only r quotient bits: choose a right inverse J for pi,
    a = pi C K(c+B phi(Ja)).
Every solution a yields y=Ja, and recover actual z by solving CN0u=y-CK(c+B phi(y)). Conversely every compatible y projects to a solution a. The projection of the actual nonlinear term, not the unprojected phi, is all that must be invariant. For explicit affine/Boolean source circuits one can verify (3) via actual gate identities, e.g. if each relevant nonlinear observer factors through pi, or if discarded components are killed by pi C K B. No exponential black-box semantic check asserted. Without (3), restricting y to J-images is merely sufficient, not equivalent; changing y within W can change phi. If r=0 compatibility automatic for every y, same full-rank conclusion.

This lets the free guessed membership bits cancel linear feedback and simultaneously remove a large part of nonlinear observed feedback; their number and how the actual constructor uses them matter, not just the nominal number of code classes. ROOT1551's deterministic theorem allows fixed k, or sufficiently small logarithmic k by known comparability; randomized NP-not-in-P/poly route permits O(log M_input) k and inverse-polynomial acceptance on hard-product samples. The full source input X must consist of arbitrary independent actual keys (not a specially satisfiable family), so the complexity implication cannot be obtained by hardcoding favorable formulas.

## 4. Arithmetic normalization: eliminate candidate-fibre divisibility before contracting

Every compatible y has exactly 2^{N-rank M} full z lifts (affine translate of ker M), independent of y. This gives an exact potential obstruction to direct mod-2 success contraction: uniform lift-independent weight W(y) summed over all acceptable pairs (m,b) gives
    S_full = 2^{N-rank M} sum_{y:R(y)=0} W(y).
At precision h≤N-rank M, S_full is identically zero mod 2^h irrespective of actual valid candidates. At odd primes the factor is a unit. If we instead use the actual canonical section z(y) as candidate representation (one per syndrome), then
    S_section = sum_{y:R(y)=0} W(y)
with no spurious 2-adic valuation. There is an exact source-preserving validity map, not Division by a nonunit: each section candidate directly decodes a verified full pair; and each full candidate gives its syndrome (and hence some valid full candidate, though not necessarily its same original m,b). When certificate acceptance depends on the particular full lift by further real conditions, include those equations in the residual or verify that all compatible lifts pass §1; the factorization cannot silently drop constraints.

Under (3), additionally every descending quotient solution a has 2^{dim W} compatible y lifts; selecting J a eliminates that second uniform factor for quotient-dependent weights/validity. These normalized source sets are defined by the public affine map independent of unknown actual X witnesses. For a genuine A1 proof one must construct the placed success/failure labels on this normalized source and independently prove strict budget there; do not divide an existing integral anchored proof by arbitrary powers of 2 or assume its geometry unchanged. The normalized source is the actual certificate candidate family that ROOT1551 needs. If residual acceptance itself has a verified nonzero low-prime scalar or genuine A1 placed success, use extraction on the selected section, not the artificially repeated full lifts.

For source evaluation, compute z(y) via the fixed echelon linear section of M applied to (c+B phi(y), y). Thus all candidate postprocessing is actual public affine after phi, with explicit polynomial certificate generation. If φ and the signed normalized checker have exact modular transfers from G1546, use them on y (or a) before postprocessing; no penalty from old mask dimensions. ROOT1551.2 needs only scalar prefix contractions, so one may apply variable pinning and product sum directly to this normalized residual. This exact fibre normalization is a genuine reduction in the source arithmetic precision cost, not a new strict A1 nonvanishing argument.

## 5. Limitations and meaningful scope

Even a unary source with a raw key that is tautology for its own mask bit NO and contradiction for YES yields m=T(m,b)=1-m, independent of b, and is inconsistent for all b. In (1) the equation is 0=1, A has no free truth control. No generic source proof guarantees that arbitrary independent SAT inputs have usable free truth-control rank; merely adding unused Xi creates zero columns and larger redundant lift multiplicity. Nor may one insert independent input truth bits into arbitrary actual source functions without a verified syntactic or guarded witness-equivalence transformation. A raw compositional status can be affine in b only with appropriate monotonicity for fixed code/control; our decomposition assumes true public status identities and does not implement SAT complement. Code-visible b may affect which positive constructors are selected, so joint status need not be monotone in b.

The class where full augmented rank or small quotient follows from actual symbolic source can handle conditional certificates unavailable to fixed-b feedback theorems. The algebra by itself is elementary; ATA is useful on residuals when actual strict bounds and contraction can be certified, and the section prevents irrelevant modular cancellation. No theorem here obtains ordinary PV1 independence from P!=NP or NP-not-in-P/poly absent source coverage. No claim of full native compiler implementation. Tests below check exact affine feasibility, lifts, quotient and modular fibre identities, not actual general proof normalization.

## 6. Dense conditional truth predicates rather than one selected vector

One compatible syndrome y also defines a whole affine family of prospective independent SAT truth vectors, not just the canonical one from §2. Write M=[M_m M_b] according to z=(m,b), and r_y=(c+B phi(y),y). Let J_0 be a row basis of the left nullspace of M_m. Then
    exists m: M_m m + M_b b=r_y  iff  J_0 M_b b=J_0 r_y.
For compatible y the right-hand system is consistent. Its codimension in F2^k is exactly
    d_b=rank(J_0 M_b)=rank(M)-rank(M_m).
Proof: J_0 has kernel im M_m, hence the rank on im M_b is the dimension of (im M_m+im M_b)/im M_m. Therefore the resulting feasible truth predicate has exactly 2^{k-d_b} masks, density 2^{-d_b} under uniform independent bits, irrespective of code-mask lift dimension. For ANY accepted b, a polynomial Gaussian section m(b) gives the actual mask (e(X,m(b),b) built before hypothetical positive witnesses). The uniform source replay template of §1 certifies the whole implication
    J_0 M_b c(X)=J_0 r_y ==> exists actual Pass_P,
using the real b=c(X) only as a hypothetical quantified branch of the certificate proof, NOT computing it inside the factory. Sound fixed checker must verify the uniform template, linear decoder and polarity claims for every b in the predicate, not only one b; if the template is merely per-mask, this dense implication does not follow automatically.

This combines with ROOT1559's dense-mask hardness criterion: if d_b=O(log n) then the verified accepted truth predicate has inverse-polynomial density even with polynomially many independent arbitrary input keys. The actual source acceptance need only provide a single compatible y, e.g. rank theorem or independently verified A1 extraction, rather than enumerate true masks. Hence many unknown truth coordinates can repair source feedback without paying 2^{-k} in the acceptance bound; only independent affine constraints not resolved by the actual code mask cost density. Adding unused truth bits can make density large but cannot fix inconsistent source equations. In particular no free inference of uniform conditional template or rank coverage from arbitrary E/PV proof. This is a conditional source-level strengthening, not a new general independence result.
