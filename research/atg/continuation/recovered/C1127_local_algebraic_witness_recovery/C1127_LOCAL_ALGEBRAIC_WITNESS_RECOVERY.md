# ATG Cycle 1127 — A local algebraic certificate for recoverable SAT witnesses

27 December 2026. Priority: sufficient conditions for conventional P=NP or P≠NP independence from PV₁ or stronger. This cycle establishes a conditional theorem using local polynomial structure of verified search success, not global SAT truth-table rank. It does not establish that ordinary SAT algorithms satisfy the new condition, prove P≠NP, or give a complete Lean nonstandard-model proof.

## 1. Main result

Fix one deterministic polynomial-time search routine S. Its output on a raw SAT formula is interpreted as a candidate witness and checked using the exact verifier. Optionally S additionally receives a common shared descriptor a of length polynomial in a base m. S need not be correct on arbitrary inputs. For each satisfiable original CNF F, let q be the number of *padding* bits and L a desired raw input length. Form the padding cube F_x, x∈{0,1}^q, as follows:

* Append q clauses, with slot bit 0 selecting x₁∨¬x₁ and bit 1 selecting ¬x₁∨x₁. Both are legal 24-bit tautological clauses in the six-token native grammar, and differ in sign order. Every original assignment extends to the padded formula; no satisfiable formula becomes unsatisfiable.
* If an exact target length L is desired, require L divisible by 3 and L≥|F|+24q+66; append the remaining exact C1125 padding (the at-most-three tautological clauses with repeated literals). The appended marker is outside raw length. For all x, the same L and the same original formula are preserved.
* Define g_{F,L,q,a}(x)=1 only when S on F_x returns a valid satisfying assignment for that *actual* padded formula. A success can be projected to a valid original witness by trimming the assignment to the original maximum positive unary variable index. The empty conjunction is handled by extending/trimming the dummy x₁. UNSAT never has a valid projected witness. When empty shared a is used, suppress it.

**Local one-sided algebraic certificate (LAC).** There are fixed constants c and per-scale standard integer profiles R_j,d_j,E_j such that for every k and M there exist a base m≥max(2,M), a common a with |a|≤m^c (possibly empty), and for every j≤k and every satisfiable F of raw length≤m^j a padding cube (L,q), with L,q≤m^{R_j}, on which there exists a nonzero reduced multilinear polynomial P: {0,1}^q→F₂ of degree at most d_j satisfying

    |{x : P(x)=1 and g_{F,L,q,a}(x)=0}| ≤ e,
    e ≤ m^{E_j},   q≥d_j+ceil(log₂(e+1)).                      (LAC)

The polynomial and coefficients are not supplied or presumed efficiently computable. Its degree is fixed for each scale j, independent of k,m,F. The assumption is **one-sided**: g can have arbitrarily complicated additional success points outside P's support. The zero-error exact low-degree success-mask case from the proposed investigation is included (set P=g). The cube, certificate and exceptional set may all vary by instance. Parameters for each cube may be obtained nonuniformly because the eventual verified enumeration removes the need to know them. We can alternatively allow short symbolic L,q, d and e descriptions with the corresponding bounds.

**Theorem.** LAC implies the C1125 WI witness-information condition, hence the C1121 polynomial-cut criterion PC. Consequently P≠NP together with LAC implies that the literal conventional total-decision SAT sentence D (standard meaning P=NP) is independent in full Buss T₂+U_b, including the indicated weaker PV₁ and TV⁰ presentations. U_b denotes all true universal closures of bounded formulas. This is a new-to-project explicit sufficient condition, not a claim of unconditional independence.

The proof below gives an actual deterministic hitting procedure needing only access to S and its verifier, not to P, its coefficients, or a mechanism recognizing the exceptions.

## 2. Algebraic hitting, two explicit robustness constructions

**Ordinary low-weight hit.** Every nonzero degree≤d reduced multilinear F₂ polynomial has a value 1 at a Boolean point of weight at most d. Standard proof: the coefficient of a monomial supported on A is the XOR of all evaluations on indicators of B⊆A. If all indicators of weight≤d vanish, every coefficient through d vanishes, so the polynomial is zero. Equivalently, write P=P₀+x₁P₁ and induct on variables: when P₀ is nonzero recurse on it; otherwise P₁ is nonzero of degree≤d−1 and choose x₁=1. Lean checks the stronger theorem that **every translated radius-d Hamming ball hits every nonzero degree≤d polynomial**. This is the classical low-degree information-set property of Reed–Muller codes.

### Construction A: disjoint translated balls (the original target)

Let b=ceil(log₂(e+1)). If q≥(2d+1)b, choose e+1 distinct b-bit codewords, repeat each code bit 2d+1 times, and fill remaining coordinates with zero. Their radius-d Hamming balls are pairwise disjoint. Each ball contains at least one P-positive point by translation invariance. If all candidate points in their union failed g, there would be at least e+1 distinct P-positive failures, contradiction. Enumerate all balls, stopping once the actual verifier succeeds. Number of candidates ≤(e+1) Σ_{i≤d} binom(q,i), bounded by (e+1)(q+1)^{d+1}. Lean proves repetition-code distance, ball enumeration exactness, ball-count bound, disjointness and the one-sided pigeonhole argument for an arbitrary error list.

### Construction B: sharper origin coordinate subcubes (improved)

We can weaken the dimension requirement to **q≥d+b**, while retaining polynomial enumeration.

1. Enumerate supports A⊆[q] of size at most d. For each, choose a deterministic coordinate set T_A⊇A of exactly d+b coordinates (e.g. add the smallest unused coordinates).
2. Evaluate all Boolean points supported on T_A, setting the other coordinates to zero.
3. Stop once the actual search routine produces a verifying witness.

By the ordinary hit lemma some support A≤d satisfies P(1_A)=1. For the corresponding chosen T_A, the restricted polynomial P restricted to that coordinate subcube is nonzero, with degree still ≤d. The classical Reed–Muller minimum-distance bound says it takes value 1 at least 2^{(d+b)-d}=2^b>e points. At least one must survive the actual one-sided error set. No knowledge of A or P is required. Candidate enumeration length is at most

    2^{d+b} Σ_{i≤d} binom(q,i)
    ≤ 2^{d+b}(q+1)^{d+1}.

This improves the feasibility condition on q from multiplicative to additive. Lean proves the minimum weight bound, restriction degree/evaluation, injectivity of coordinate embeddings, existence of a coordinate subcube covering a given low-weight point, and the robust subcube witness theorem. The mathematical enumeration proof above works for **every deterministic extension** of a successful low-weight support, not only for an existentially selected subcube. The actual algorithm enumerates those extensions canonically.

If q<d+b but q itself is sufficiently small and there is independently at least one g-positive point, directly enumerate the whole cube; LAC uses the cleaner dimension hypothesis to ensure nonemptiness despite errors. No nonemptiness of actual g follows from a nonzero P if the error budget is large enough to erase the whole support.

## 3. Transfer to conventional independence via WI

At each fixed j, q,L,e are polynomial in m and d_j is a fixed standard integer. A short verifying padding hint consists of binary L,q, the value b (or its bound), indices of A (at most d_j of them), and one (d_j+b)-bit vector giving the choice of assignment in the canonically extended T_A. Its binary length is

    O(log L+log q+log(e+1)+d_j log(q+1)+d_j)

and hence O_j(log m). Given F and a, this is a program (or data in a fixed interpreter) that generates F_x in time polynomial in L, executes S (polynomial in L+|a|), and projects the verifying assignment in polynomial time. Its conditional Kt cost |p|+log(runtime+2) is ≤a new r_j floor(log₂ m), for arbitrarily large m. At least one such hint is guaranteed by Construction B. That is exactly WI. It may also be found directly by finite enumeration over L,q,b, supports and subcube points under their polynomial scale bounds, using only verified successes. The code never attempts to synthesize or recognize P. Actual UNSAT inputs cannot produce verifying outputs. C1125's WI⇔PC (single reusable descriptor, exponent profile independent of k,m, no nonstandard advice-selection computation assumed) then supplies D in a full polynomial-length-cut model of T₂+U_b. P≠NP supplies the standard ¬D model. That is the claimed conditional independence, with the actual native conventional sentence, not merely a specific quadratic lower-bound formalization.

The useful tradeoff is more general than constant d per scale: a varying d is allowed if d log(q+1)+d+log(e+1)=O_j(log m) with fixed per-scale constants. This explains exactly when the padding coordinates can be encoded in logarithmic witness information. It does not make a generic logarithmic degree sufficient when q itself is polynomial in m: that typically costs log² m bits.

## 4. Why the hypothesis is plausible as a geometric target, and what it does NOT assume

Global low rank was ruled out as a practical proxy for SAT tractability in C1126. LAC is different. It is an algebraic **certificate of a local island of successful execution**, on syntactically different but semantically identical formulas. No full correct length, no uniform approximation of SAT across all inputs, and no global decomposition of the entire SAT truth tensor is required. For example:
* If the solver's successful strategy is forced by d specified padding bits, its indicator is a product of at most d affine linear factors of degree 1. It gives P of degree≤d. The rest of the success mask can be anything.
* More generally if a successful computational strategy is controlled by a fixed number of affine parity tests, each specified outcome along that branch is a degree-one factor. Their product is a certificate for the branch, even if the tests depend on many padding bits. For low-degree tests, add their degrees. This is a local algebraic condition on the algorithm. A bounded exceptional set of failed executions inside the branch is dealt with by the robust theorem.
* A solver may deliberately interpret tautological clause orders as hints. Ordinary SAT solvers often discard or ignore tautologies, so low-degree success under padding is emphatically not established for them. If S ignores padding and never succeeds on F, its success polynomial is zero, which violates LAC. The meaningful research target is to show that a concrete witness generator admits a nonzero structurally simple successful strategy per instance at the needed scales, not to note that a degree exists.

**Uniformity stop test.** If the same bounds on q,L,d,e were globally polynomial with one constant d and a fixed no-advice S for **every** sufficiently large F, enumerating all candidate padding lengths, supports and points would solve SAT uniformly in P. Under P≠NP such an eventual global premise is too strong. Our local profiles may vary with j but are fixed for that j, precisely as required by PC; a different polynomial exponent for increasing window width is not one ordinary robustly-often algorithm. Fortnow–Santhanam §1.1 already discusses padding lengths + verified downward self-reduction. This cycle does not claim novelty for that device. The new candidate is the particular one-sided local algebraic certificate plugged into the existing full-T₂ cut criterion, with a concrete robust constructive search.

## 5. Limitations: black-box rank/sparsity/probability are insufficient

The rank-one mask δ_z(x)=1 iff x=z is a product of one-bit functions and has CP rank one but algebraic degree q. If z is unknown and arbitrary, every black-box universal hitting set must contain all 2^q possible z, even though each function is rank one. If z has a known simple description, recovery can still be easy despite its high degree. Degree is a sufficient strategy constraint, not a necessary information measure.

A more quantitative obstruction covers sparse negative-conjunction expansions. Suppose g is XOR of R products of literals, each with at most d positive x_i factors and arbitrarily many negative factors (1+x_i). Let A be a minimum-cardinality successful support, |A|=t. Set all coordinates outside A to zero. Then restricted g equals the delta at all ones on A. Substitute y_i=1+x_i. Its reduced polynomial is ∏_{i∈A}(1+y_i), which has exactly 2^t distinct monomials. Each surviving term of the original R products expands in y into at most 2^d monomials. Therefore 2^t≤R2^d, so g has a hit of weight ≤d+floor(log₂ R). This is exact in a useful limiting case: take δ_A with A of size t and expand its t positive literals as 1+(1+x_i), yielding R=2^t negative-only products. For t≈log₂ q these are polynomial-rank XOR-of-conjunction representations, yet the possible unique supports A number binom(q,t)=q^{Ω(log q)} (for large q). A universal deterministic black-box hitting set must contain them all. Thus general polynomially many rank-one summands even with zero positive-width do not give a polynomial black-box hitting algorithm. We need fixed per-scale degree/description budgets, or stronger constructive structure. Abstract high success probability also fails to force a deterministic small hitting set against unknown adversarial locations; the low-degree lower support and bounded one-sided errors are crucial.

The above obstruction is a mathematical counting argument; its finite expansion identity has exhaustive Python checks, not a general Lean coefficient-count theorem.

## 6. Audit and related research

Lean 4.26.0: reduced ANF, XOR addition, zero coefficient equivalence, syntactic degree, translated hit, exact executable ball enumeration/size, minimum nonzero Reed–Muller weight, repetition-code distance, one-sided pigeonhole, coordinate-subcube restriction and robust count, exact native cube padding, projection and soundness. Both robust recovery forms are checked with actual semantic witness verification. Imported C1121 and C1125 modules rebuilt with pinned Lean. All printed dependencies are standard foundations; no sorryAx. Mathematical transfer WI/PC and compiler/model remain separate.

Classical source context: Reed–Muller evaluations/degree and generator matrix, https://homes.cs.washington.edu/~anuprao/pubs/rmkrawtchouk.pdf §2.2; Reed–Muller minimum weight and affine substitution, Atri Rudra et al., *Essential Coding Theory*, https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/prev-ver/web-coding-book-Jan31-2022.pdf, Chapters 9 and 15. Fortnow–Santhanam *Robust Simulations and Significant Separations* §1.1, https://lance.fortnow.com/papers/files/robust.pdf, already uses exact/padded SAT lengths with witness verification; prior results do not by themselves establish the local success-polynomial premise. Prior C1121–C1126 note Ben-David–Halevi, Wittcop, and Appendix A of Bydžovský–Krajíček–Oliveira, https://www2.karlin.mff.cuni.cz/~krajicek/consistency-lmcs.pdf#page=15; distinguish fixed named-function nonprovability from unrestricted D. No novelty claim for Reed–Muller distance, interpolation, ordinary padding, or Levin enumeration themselves. The candidate contribution is the one-sided local geometric certificate, its stronger robust recovery construction, and the C1125 WI/C1121 native full-T₂ transfer.

Reproduction: pinned Lean 4.26.0 archive SHA256 873c252b1c6b1392e5720ad8d5a137aabbe72c9f96a930fdb5a1dd1ddc5da454.
    lean -o RobustWindow1121.olean RobustWindow1121.lean
    LEAN_PATH=. lean -o SparseLengths1125.olean SparseLengths1125.lean
    lean -o LocalPolynomial1127.olean LocalPolynomial1127.lean
    LEAN_PATH=. lean LocalPadding1127.lean
    python check_local1127.py
No public repository changes.

Verification results: 59 new checked theorem declarations (43 polynomial and 16 padding, all printed axiom dependencies audited), 136,085 finite controls as counted in the bundled logs. The padding module's semantic check permits a candidate of at least the original maximum variable length and uses a default value when reading absent bits. The operational SAT verifier in the theorem is stricter: check exact padded assignment length as in Paper II. Actual verification implies the semantic check used for projection, so the Lean projection theorem applies; the displayed sufficient hypothesis concerns the actual verifier, not this relaxed check. The full physical verifier and nonstandard model transfer are not newly formalized in these modules.
