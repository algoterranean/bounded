# ROOT1439 — SAT-dependent, constant-gap integral tensor-power comparison invisible over fields

## Result and significance

Following Patrick's explicit priority, this is an actual problem-specific arithmetic tensor construction rather than another modular rank algorithm. Given a Boolean CNF with n variables, a polynomial-size verifier evaluates a succinct family of integer diagonal (two-site) tensors. Their exact integral conversion cost is 1 if the formula is UNSAT; if SAT it has a uniform constant multiplicative gap, at least 7/6 per tensor copy. Rational rank, mod-p rank, and indeed ALL residue-field base changes of these two tensors agree regardless of satisfiability. The actual obstruction is prime-power precision, not finite-field rank. We prove the finite local comparison and tensor-power bound directly, without assuming the full adelic theorem or arbitrary asymptotic spectrum classification. This is a concrete way of translating SAT into the *geometry of arithmetic representations* and amplifying a single witness. It is not an exponential running-time lower bound or independence result. The matrices are succinct, exponentially large as explicitly tabulated objects; verifying equality or an exact restriction of arbitrary succinct matrices is not automatically NP.

## 1. Exact comparison and prime-power rank

Fix prime p, V=Z_(p), fraction field Q. A diagonal integer matrix D=diag(p^{a_1},...,p^{a_m}), a_i>=0, has a prime-power precision profile

    r_s(D) = # {i: a_i<s}, s>=1.

Claim: r_s(D) equals the least rational matrix rank of any V-valued matrix congruent to D modulo p^s V. Upper bound: replace entries with a_i>=s by zero. Lower bound: retain the row and column indices i with a_i<s. In a congruent matrix E, each diagonal entry has valuation a_i and off-diagonal entries have valuation at least s. After factoring p^{a_i} from each retained row, the residual matrix is congruent to identity modulo p (since s-a_i>=1), hence has a unit determinant; the selected minor is nonzero. Thus rank_Q E>=r_s(D). This proof works on exponentially large explicit matrices without dimension-dependent error. General matrices with Smith invariant factors admit the same statement using invertible p-integral row and column operations.

Suppose T and Q are such diagonal matrices and T=A (Q^⊕c) B with V-linear coefficient matrices A,B. For each s truncate Q^⊕c to a congruent matrix of rank c r_s(Q), and then apply A and B. The result is congruent to T modulo p^s by V-integrality, and its rational rank is at most c r_s(Q). Therefore

    r_s(T) <= c r_s(Q) for every s>=1.

For 0<θ<1 let

    Z_θ(D) = Σ_i θ^{a_i} = (1−θ) Σ_{s>=1} θ^{s−1} r_s(D).

The identity follows by summing the geometric series for each a_i. Thus Z_θ(T)<=c Z_θ(Q). For tensor products of diagonals, exponents add, so Z_θ(D⊗E)=Z_θ(D)Z_θ(E). For any c-copy integral linear map from Q^⊗N to T^⊗N (the exact relative comparison of equal powers),

    c >= [Z_θ(T)/Z_θ(Q)]^N.

There is no asymptotic overhead; log Z is exactly additive, and log c/N≥log ratio. The proof is dimension-uniform and uses the same prime-power valuations controlling all N. It is an elementary two-site case of arithmetic comparison; compare Sheshadri arXiv:2612.00999 Thm 2.21/example 2.22, which gives the exact max over θ for weighted diagonals. No claim of priority for Smith or weighted spectral facts.

## 2. Succinct SAT tensor with constant gap

Let F be a legal raw CNF on n>=1 Boolean variables (if n=0 add one harmless unconstrained variable with genuine assignment lift, not an unverified assumption). Let M=2^n. Choose a fixed prime, e.g. p=2. For each a∈{0,1}^n set e_F(a)=1 if Val(F,a), and n+1 otherwise. Define

    T_F = diag(1, (p^{e_F(a)})_{a∈{0,1}^n}),
    Q_n = diag(1, (p^{n+1})_{a∈{0,1}^n}).

The anchor index ⊥ with entry 1 keeps both positive. Both matrices map to exactly the same rank-full diagonal equivalence class over Q and over every F_q for q≠p, and to the same unit-anchor matrix over F_p. Their entries have O(n log p) bits; a uniform polynomial-size succinct description is a Boolean comparator on row/column index (including anchor) and actual evaluation of F on n bits, followed by choosing 1, p, p^{n+1}, or 0. No knowledge of SAT(F) enters its circuit. An explicit tensor network can be made from the fixed polynomial-size Boolean verifier using local gates and copy constraints (may have high bond width). The construction is polynomial in legal raw CNF length with binary variable naming and remains so with our larger unary variable encoding. It is not a polynomial-size explicit dense matrix; M exponential.

If F UNSAT, T_F=Q_n as literal polynomials/matrices, and identity yields copy cost 1 at all powers N. If F SAT with s>=1 actual witnesses, at θ=1/2,

    Z(Q_n)=1+M*2^{-(n+1)}=3/2,
    Z(T_F)=3/2+s*(1/2−2^{-(n+1)}).

Because n>=1, the increment is at least 1/4 and the ratio is at least 1+(1/4)/(3/2)=7/6. Thus every integral V-restriction using c copies of Q_n^⊗N to produce T_F^⊗N requires c≥(7/6)^N, for every N>=1, all formulas and n>=1. The matching trivial upper bound via exact coordinate expansion is not needed. The uniform per-copy logarithmic gap is log(7/6)>0 and disappears under every field base change despite tensor powers. The exponent padding n+1 is essential: if nonwitness valuations were only 2, one witness could be diluted by 2^n nonwitness weights, yielding exponentially small price gap. Here θ^{n+1}*2^n=1/2 exactly. This exponent padding reflects the actual number of possible witness strings, has polynomial coefficient bit length, and ensures any one witness is geometrically visible. The equality threshold ρ=1 vs ρ>=7/6 is therefore coNP-hard (and SAT-hard in the yes-gap orientation) for succinct integral diagonal tensor comparison. With the promise of our constructed family, the equality case is exactly UNSAT, the gap case exactly SAT. This is not an assertion about arbitrary explicit matrix rank hardness or a new complexity separation.

## 3. Application target to actual proof certificates and remaining gap

For the actual R1427 terminal-negative certificate relation, let a be the final submitted/candidate witness (always polynomial raw size in F). A genuine negative terminal certificate from a uniformly total compiler family forces no valid a, so the encoding T_F=Q_n. In a positive terminal situation the actual submitted a verifies and gives a particular low-valuation p-entry, yielding explicit local witness of the geometric gap. Thus our *one-bit intrinsic polarity* lemma yields a family in which the honest terminal polarity corresponds to exact integral comparison versus fixed positive per-copy gap. This is a genuine joint target using the original raw verifier. It does not use arbitrary padded output labels or fabricate a negative certificate. But it does not prove that a hypothetical W reaches any given F, nor that every UNSAT F has polynomial-size verifiable identity/restriction certificate in a succinct format. Merely outputting identity on Q_n verifies nothing: checking T_F=Q_n of succinct matrices is precisely UNSAT. A native PV proof of ¬D would need to generate an independently verifiable arithmetic restriction certificate of the equality case on all UNSAT targets to force NP=coNP, or an actual uniform reduction of SAT-pair selector to this gap to collapse PH. The new constant-gap comparison makes the obstruction quantitative but cannot replace this bridge.

## 4. Five-step comparison to the arithmetic proof technique

1. Problem-specific actual tensor: T_F, computed by the raw verifier, not an unevaluated hypothetical resource conjecture.
2. Powers: Zθ exactly multiplicative, per-copy logs additive.
3. Local arithmetic: r_s is the exact optimum rational rank among congruent integral matrices at precision p^s, so all precision levels contribute; θ=1/2 weights them, revealing a genuine SAT witness as p rather than p^{n+1}.
4. Uniform comparison: V-linear restrictions preserve congruences at every s and cannot increase rational rank; the weighted combination gives the required dimension-independent relative bound, an exact two-leg analogue. It is *not* the entire multi-place adelic inequality for placed higher-order tensors. A multi-prime version can replace p^e by (product of fixed primes)^e, giving the same gap at each prime but the global coefficient-height budget grows accordingly; no free arithmetic savings.
5. Per-copy limit: log c/N>=log(7/6) uniformly. The result is stronger than finite-field reductions (which erase the witness distinction) but restricted to exact integral relative copy cost. Next aim to connect actual proof-source transformations to low-cost integral restrictions and show a contradiction with the above gap, not merely derive more artificial weighted diagonals.

## 5. Stronger explicit input format and normalized global determinant calibration

For ordinary CNF F the entry function needs no arbitrary Boolean-circuit oracle: on Boolean assignment bits a,

    S_F(a) = product over clauses C of [1 − product over literals ℓ in C of (1−ℓ(a))],
    t_F(a) = p^{n+1} − (p^{n+1}−p) S_F(a).

This is a polynomial-size constant-depth unbounded-fanin integer arithmetic expression, with polynomial-bit constants. For a,b bit strings multiply by the equality factor product_i [1−a_i−b_i+2a_i b_i] to produce diagonal entries, and add a mode bit for the one anchor (unused labels zero padded). Thus the reduction applies to Boolean-index arithmetic-circuit-succinct diagonal matrices (and directly to polynomial-description tensor networks with copy/constraint factors), not just unrestricted arbitrary succinct encodings. It has no uniform-bound treewidth assertion. Over any field of characteristic p the only nonzero diagonal is the anchor; over fields of any other characteristic all diagonal entries are units. The output pair is thus exactly equivalent after every field base change from Z.

For fully explicit rank-r integer A with positive determinant-divisor Δ (gcd of its nonzero maximal minors), Smith form gives local valuations a_{pi}, Σ_i a_{pi}=v_p(Δ). In A^⊗N there are r^N nonzero diagonal entries whose total p-valuation is N r^{N−1}v_p(Δ). Since each omitted entry in an optimal precision-s_p approximant costs at least s_p valuation, writing R_p(N,s_p) for exact minimal rational approximant rank yields

    Σ_p (s_p/N) log p [1−R_p(N,s_p)/r^N] <= log Δ/r.

This is an explicit dimension-uniform multi-prime local-to-global bound derived from the same finite-rank lemma; no geometric extra assumption needed for two sites. Δ=1 forbids all local rank savings. E.g. positive control J_3−I_3 (binary unequal-label matrix) has Smith diag(1,1,2), so R_2(N,s)=Σ_{j<s} binom(N,j)2^{N−j}, with exponentially small fraction for s=ceil(αN), α<1/3, by binomial concentration. It nearly saturates the normalized global bound as α increases to 1/3 after N→∞. This was separately suggested by the literature-research pass; it is classical determinant/valuation arithmetic. The normalized determinant average can dilute a rare witness for our SAT matrix, unlike the weighted θ comparison which deliberately balances the exponentially large high-valuation population. Neither operation alone proves anything about PV₁ proof source reachability. For deterministic trace/witness incidence, a full-rank unit minor gives Δ=1, as A1435/L1434 independently show. Hence use mixed source-related cuts or independently justified integral lifts rather than repeat raw deterministic trace powers expecting savings.

Verification: 3 Lean named arithmetic probes (cross-multiplied 7/6 gap, zero-witness equality, multiplicative power inequality), no sorryAx; 67 exact witness-count gaps, 1,072 tensor-power/precision summation identities, 6,432 residue-field endpoint controls. These are support checks, not a complete formalization of the ring restriction theorem or the full asymptotic spectral theory.

## 6. Connection to the actual adelic product inequality: exact two-site local gap, no invalid subtraction

For the primary ADL Theorem A.1 (pinned source in prior LIT_Eto assessment), place the two legs a unit distance apart. Use λ=1 and p=2; take the integral tensors over a totally imaginary extension of Q, e.g. Q(i), and normalized finite abs-value |2|_v=1/2 for v|2. The global geometric H is log(M+1) for both full-rank T_F and Q_n. By scalar and direct-sum rules each admissible local functional at v|2 gives P_v(D)=log Σ_i 2^{-a_i}=log Z_{1/2}(D). Other finite places see every diagonal entry as a unit, hence P_v=H. The weights over v|2 sum to one. Thus exact local deficit difference is

    (H(Q)-P_2(Q)) − (H(T_F)-P_2(T_F)) = log(Z(T_F)/Z(Q)).

This is zero for UNSAT, ≥log(7/6) for SAT; both values multiply by N on powers. This is the exact value produced by the primary geometric local-functionals themselves, not only a formal analogy to their method. It also supplies the correct finite-prime input to the adelic comparison with completely uniform scaling. However the global product inequality bounds *each* finite-place deficit by its own height, and is compatible with both cases. In the one-witness case the difference of the Euclidean log-coefficient norms can be tiny (on the order of 1/M), though the local-value difference is constant; subtracting two one-sided product inequalities to infer relative height control would be invalid. To get a contradiction from the full adelic mechanism we require a problem-specific transformation linking T_F to Q_n, or a common correlated approximation for which the product comparison applies to a single encoded tensor. This is why exact integral restriction monotonicity proves the relative gap here and the adelic sum by itself does not prove an independence result. Next track should specifically seek source-preserving restriction/approximation relation whose available arithmetic bit budget is incompatible with this gap, without padding-dependent proof resource credit.

## Prior work caution

Sheshadri 2612.00999 gives the weighted-diagonal DVR relative cost formula and a fixed two-by-two example; root construction instantiates it on arbitrary verifier assignment families with a constant-gap padding. Succinct matrix equality hardness and #SAT tensor-network encodings are established topics, e.g. Lohrey–Schmidt-Schauß, *Processing Succinct Matrices and Vectors* (author source https://www.eti.uni-siegen.de/ti/veroeffentlichungen/14-csr.pdf). Thus do not claim generic novelty for succinct equality hardness, SAT tensor encodings, or integral-vs-field distinction. The specific combined SAT gap with all field endpoint costs one, constant rate, arithmetic-circuit-succinct nontrivial entries and explicit proof-transfer target is the candidate research contribution; initial search found no direct same statement, not a complete novelty audit.

## 7. Stronger counting-complexity consequence using the cited exact diagonal formula

The fixed local normalized spectral value at θ=1/2 actually encodes the *entire number* s of valid assignments: 2^{n+1} Z(T_F)=3M+s(M−1). Thus exact evaluation is #SAT-hard, and approximation to constant absolute error of the normalized value Z (not of log Z) recovers s by rounding, because Z(T_F)/Z(Q)=1+s(M−1)/(3M) has increments >=1/6. The integer-scaled value lies in #P by ordinary weighted nondeterministic branching with polynomial-bit weights, if one wishes to classify it as a counting function. A constant additive error in the **logarithmic** geometric price does NOT recover s exactly.

Using the independent external exact relative-cost formula of Sheshadri Theorem 2.21 (weighted diagonals, positive anchor), not merely our local lower bound,

    ρ_V(T_F | Q_n) = 1 + s c_n,
    c_n = max_{θ in [0,1]} (θ−θ^{n+1})/(1+M θ^{n+1}).

The maximum coefficient is independent of F, c_n >=1/6, and the univariate derivative has sign of

    1−(n+1)θ^n−nM θ^{n+1},

strictly decreasing on (0,1) with one zero. Deterministic bisection at dyadic rational points determines the maximizing θ to O(n+log n) bits: |f_n'|<=1+(n+1)+nM globally, so sufficient dyadic accuracy gives |ĉ_n−c_n|<=1/(48M). Every evaluation has polynomial bit length using exponents <=n+1 and rational bisection; no #SAT query is used to compute c_n. Now if ρ is returned with absolute additive error <=1/48, solve s as nearest integer to (ρ_hat−1)/ĉ_n. Indeed numerator error ≤1/48+s/(48M)≤1/24, denominator >=1/6−1/96=5/32>1/8, yielding error <1/3. Thus **even constant absolute additive approximation to exact integral relative asymptotic copy cost on this succinct diagonal family is #P-hard in the function/reduction sense**, despite every field-level relative cost exactly1. This stronger consequence depends on the cited source's exact spectral formula, whereas the 7/6 SAT gap established above needs only explicit local rank monotonicity. It is not a claim of #P-hardness of an arbitrary relative approximation factor, log-price constant-error, or explicit-matrix input problem. Under ordinary P≠NP this blocks a uniform FP constant-additive comparison algorithm, but does not by itself prove independence. Initial novelty audit only; exact scalar evaluation/count-to-affine linear transformation is elementary once the source formula is given.

## 8. Combined native proof-specific tensor (using R1436's actual disjunction pullback)

This is the joint application of the new arithmetic method to actual source data rather than a bare SAT gadget. Fix hypothetical semantic safe-class winning source W_s as in R1427/R1436. R1436 constructs, on the fixed physically total early-YES old candidate, the exact disjunction pullback T_A querying genuine raw G∨A. It gives a polynomially bounded predicate of *complete genuine passing transformed transcripts*; a complete pass exists iff A SAT. More strongly there is a recognizable canonical subset S_A of passing transcripts with a witness-to-transcript FP section and FP assignment retraction (a full pass exposes an actual A-branch witness; canonical section uses that witness throughout). For fixed W_s and the early-YES candidate, explicit sizes poly(|A|) (exact native physical replies are short). Frame each canonical transcript in a fixed polynomial bit length m(A)>=1 with unique padding/length encoding. Its canonical membership predicate P_A(h) is FP in A,h, using original Q, literal raw branch verification, actual term source and equality with the canonical section on recovered A assignment. This does NOT consult whether A is SAT or decide A's negation. Each A assignment has exactly one canonical h and each such h recovers it, so #P_A=#SAT(A). If canonical parsimony implementation is unavailable, use full verified transcript predicate instead: SAT iff some h exists and the gap below still holds, though exact count changes.

Define T_A^W = diag(1, (p if P_A(h), otherwise p^{m(A)+1}) over h∈{0,1}^{m(A)}), and baseline Q_{m(A)}. Each is a uniform FP Boolean-circuit-succinct two-site integer tensor from public A and fixed source W_s. For A UNSAT, no passing complete transcript, T_A^W=Q. For A SAT, at least one genuine passing canonical transcript, cost ratio >=7/6 and integral equal-power conversion needs (7/6)^N copies. Every field still sees equivalent tensors; local geometric functionals as in §6 give same per-copy log gap. The succinct source term may have ordinary polynomial Boolean circuitry rather than constant-depth CNF verifier expression, but the resource and coefficient height are polynomial-bit. With parsimonious canonical subset, exact spectral cost is 1+#SAT(A)c_{m(A)}. This yields the actual **hypothetical W-dependent arithmetic tensor whose amplified comparison measures existence/count of native successful histories**, not a claim some unknown W already normalizes itself. It remains a one-sided logical reduction: efficient independent verification of a low-cost succinct integral restriction would be a sound negative certificate; arbitrary W supplies no such verification for the UNSAT case just from absence of a full pass. Hence the result gives a sharp proof-to-collapse target, not the collapse. R1436's alternate scalar weighted prefix count H(A) encodes negativity in prime-power divisibility; both encodings show why mere prime rank is insufficient, and why obtaining the right local certificate is substantive.
