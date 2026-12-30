# R2217 — Fixed-precision Boolean weight-syndrome negative receipt for actual affine history networks

This extends G2212's real affine graph holonomy and R2209's genuine status-total coefficient slice. It covers a **nonlinear global cardinality constraint even when the entire underlying affine system is consistent**. Using 2-adic weight digits represented by exact Boolean polynomials, we provide a polynomial-size/verifiable negative receipt for complete exclusion of a fixed residue class of weights. The receipt is stronger than local edge ranks, parity, or affine inconsistency, and may incorporate G2220's separately obtained bounded number of affine branches. It is restricted structural coverage, not an ordinary PV proof-to-certificate or arbitrary SAT independence theorem.

## 1. Actual affine status history constraints

Use G2212's explicitly supplied connected graph of invertible affine permutations H_e over F₂^m. Tree transport gives vertex labels P_i(x) from root x, and exact holonomy fixed-point equations (linear in root). If inconsistent, G2212's certificate already excludes all actual labels. Here suppose the equations are consistent. Ordinary Gaussian elimination computes a particular root x₀ and independent free vectors g_i, i=1..r≤m, such that all compatible roots are exactly

    x=x₀+Σ_i ξ_i g_i,  ξ∈F₂^r.

Every allowed primary vertex tuple is then uniquely determined by ξ. Root solution parametrization is obtained by exact elimination from the explicit graph, not a guessed set of successful histories. More generally direct affine constraints or a bounded family of verified affine branches with exact coverage give the same setup.

Supply q actual local status bits, each an affine linear Boolean function of one or two adjacent vertex labels (e.g. a_e·x_i+b_e·x_j+c_e). Under the root parametrization their values are affine Boolean functions b_j(ξ), j=1..q; equivalently the status code is an affine coset b+span{h_i} in F₂^q, where h_i records how varying root parameter ξ_i changes statuses. Distinguish root vectors g_i from status generators h_i. Add a global requirement

    W(ξ)=Σ_j b_j(ξ) = d,    0≤d≤q.

This is exact ordinary integer weight, not only parity. Real raw CNF encoding: use G2212's original edge XOR constraint circuits, then acyclic XOR/constant gates for each status, and binary addition of status bits to an O(log(q+1))-bit counter, followed by unit constraints asserting count d. All gates have uniquely forced auxiliary outputs; raw variable names use actual historical unary encoding, so explicit total size polynomial in graph, m, q and supplied coefficient data. Real historical Val iff genuine edge equations and exact weight condition. The raw input to R1436's conditional canonical Sec/Ret source is this actual A_{H,d}; it has one section per actual canonical root-label tuple (unique auxiliary gates), not an invented count over abstract assignments. Under fixed hypothetical source conditions, global absence of such label tuples excludes all actual full-success canonical history sections. No claim to construct source W or its native whole compiler.

## 2. Exact global status level as p-integral local network

The affine edge wire system uses integral permutation matrices and explicit local status factors. Attach a count-wire chain whose internal states c_j∈[0,q] obey c₀=0, c_j=c_{j−1}+b_j. Each globally compatible primary tuple has exactly one count-path, so projection onto c_q=d preserves multiplicities exactly. This supplies a concrete global nonlinear count condition built from local checkable relations, with each extra count wire having dimension q+1 (O(log(q+1)) bits of state), no need to materialize a q-way product of exponentially many vertex labels. The local affine status functions and count constraints have succinct explicit descriptors. The count chain adds global connectivity; it does not imply the entire history network has a small separator (D2210).

For a polynomial degeneration presentation, multiply the final count factor by t^{(c_q−d)^2}. This is a nonnegative degree≤q² integer monomial. The constant coefficient of the global image is the exact selected status-level projector, since only target count has exponent zero; there is no cancellation and no repeated-root multiplicity. In r' copies, all gaps remain nonnegative, so the constant coefficient of the power is exactly the tensor power of that level projector, even for interior d. This is an alternative to R2209's triangular status-count square, generalizing to arbitrarily many statuses with bounded count-wire dimension rather than a complete graph of cross terms. ROOT2199 loss-free extension-ring interpolation applies coordinatewise to degree q²r', over every fixed p and original precision; no factorial denominator loss. If the external maps have k fixed grouped parties the corresponding modular base-restriction count is at most (q²r'+1)m_R^(k−1) for extension degree m_R, charged explicitly. We do **not** infer polynomial overhead in the number of ungrouped parties if k grows, or a generic low-width source factorization. The direct integer level constraint itself is exact over every ring.

Below we certify that this genuine level projector is identically zero without computing all root labels or treating zero modulo one prime as absence of witnesses. The proof uses actual **binary weight residue** of labels, not zero of the final scalar count (which can vanish modulo 2 even when positive).

## 3. Exact fixed-precision residue exclusion by squarefree Boolean polynomials

Let R=F₂[ξ₁,…,ξ_r]/(ξ_i²−ξ_i). Every b_j is a degree≤1 element. For an explicit precision s≥1, define

    C(z)=∏_{j=1}^q (1+b_j z) ∈ R[z],
    H_a=[z^{2^a}] C(z)   (0≤a<s).

For any Boolean assignment ξ, evaluated C(z)=(1+z)^{W(ξ)}. Over F₂, Frobenius gives (1+z)^{W}=∏_{a : bit_a(W)=1}(1+z^{2^a}). Distinct powers of 2 have unique subset sums, so coefficient of z^{2^a} is exactly bit_a(W). In particular H_a is the actual a-th digit of integer status count, not a formal approximation to it. Lean proves the equivalent elementary-coefficient parity recurrence and its complete binary power-bit theorem (not just small samples). Its polynomial degree ≤2^a, since each coefficient multiplies at most 2^a affine status factors.

For desired integer d write δ_a=bit_a(d). Form

    I_{s,d}(ξ) = ∏_{a=0}^{s−1} (1+H_a(ξ)+δ_a) ∈ R.

Each Boolean factor equals one iff the digits match. Thus pointwise,

    I_{s,d}(ξ)=1 iff W(ξ) ≡ d (mod 2^s).

Moreover deg I_{s,d}≤Σ_{a<s}2^a=2^s−1. Squarefree monomials form the unique Boolean ANF (algebraic normal form): if polynomial evaluates zero everywhere, all coefficients zero. This follows by induction on parameters splitting P=A+ξ_r B; evaluate at last bit 0 and1 to infer A=B=0. Lean proves zero-function equivalence for the canonical coefficient tree.

### Verifiable polynomial receipt for fixed s

Compute truncated generating product up to degree 2^{s−1} in z by sequential dynamic programming; update C_k ← C_k+b_j C_{k−1} in descending k. Represent each Boolean polynomial by a sparse dictionary of squarefree monomials, addition by XOR coefficient cancellation, multiplication by union of variable supports and XOR cancellation. There are at most Σ_{e≤2^s−1} binom(r,e) possible monomials in the final indicator. All intermediate roots have degree bounded by that fixed value, and dictionary arithmetic costs polynomial in explicit graph/status data for every **fixed** s (exponent depends on s). Verifier recomputes Gaussian parametrization, exact status affine forms and this indicator; accept residue-exclusion certificate only when final dictionary empty. This is a complete standard finite receipt **for exclusion of the specified mod-2^s residue** on a consistent affine chart, since zero ANF iff all assignments miss that residue. It is sufficient, not necessary, for exact weight d exclusion. If one picks s with 2^s>q, residue exclusion is equivalent to exact-level exclusion, but the polynomial degree bound then grows with q and the algorithm is not uniformly polynomial. No implied general efficient weight-enumerator algorithm. The procedure does not claim an externally fixed exponent equivalent to a variable internal one or need nonphysical oracle access.

If I_{s,d}=0, every genuine label satisfying the affine graph misses residue δ, hence misses exact d. The actual Val(A_{H,d},w) is zero for every w; its real canonical successful-history subfamily is empty under the original R1436 assumptions. This proves a genuinely universal negative, not merely that a modular sum cancels.

## 4. Signed-overlap test as cheap exact constant-residue subcertificate

A useful special case yields simpler divisibility receipts for degenerate levels. Write affine status family as b⊕⊕_{i∈S} h_i. For each nonempty subset I define signed overlap

    μ_I=Σ_{j=1}^q (1−2b_j)∏_{i∈I} h_{ij} ∈ Z.

Exact integer XOR identity gives

    wt(b⊕⊕_{i∈S}h_i)
      =wt(b)+Σ_{∅≠I⊆S} (−2)^{|I|−1} μ_I.

This follows by expanding parity indicator (1−∏(1−2h_i))/2 over each coordinate, not dividing by 2 in a residue ring. For fixed s terms |I|>s vanish mod 2^s. The residue is constant wt(b) on the whole coset **iff** 2^{s−|I|+1} divides μ_I for each nonempty |I|≤s. Sufficiency by substitution. Necessity by integer finite Möbius inversion: each coefficient (−2)^{|I|−1} μ_I is a signed weighted sum of wt differences on all subsets of I; constancy mod2^s forces divisibility of that coefficient, hence the stated condition. This uses at most Σ_{i≤s}binom(r,i) signed overlap checks and avoids ANF multiplication in this constant-residue case. For b=0 it recovers the familiar binary divisible-code overlap condition. The full ANF receipt is strictly more general because it can exclude a residue when other residues remain varying. It works at a fixed prime precision without any local coefficient approximation.

## 5. Actual nonlocal negative examples and implications

Take F₂³ root freedom, with consistent identity-labelled graph edges linking copies of root. Let the seven statuses be the seven distinct nonzero linear forms on the root. Every individual status takes both bits and any pair jointly attains all four assignments (two distinct nonzero functionals independent over F₂). All edge constraints and the whole underlying affine network are consistent, and every status vector has even weight. Nevertheless weights are 0 at root zero and exactly 4 at each nonzero root. Therefore target d=2 passes the trivial even-parity test but is impossible modulo 4. Signed-overlap receipt: each generator has weight 4; each distinct generator pair overlap size 2; checking s=2 confirms constant residue0. No duplication of a status to manufacture divisibility.

Remove one form, keeping six distinct forms; nonzero root weights are 3 or4 (both occur), zero root weight0. Modulo4 the attainable residues are {0,3}; target d=2 still excluded, despite nonconstant residue, and full ANF finds the zero indicator. Again every individual and pair of statuses is unconstrained locally. This is a genuine nonlinear negative case not covered by linear holonomy inconsistency or constant-residue criterion. Both examples are actual raw XOR/count CNFs with unique gates and checked literal Val; positive count targets produce genuine full old-Q packets in controls. The entire affine tree plus weight graph must be recognized/verified, not inferred from edge ranks or arbitrary W syntax.

As with G2212, for actual raw A_{H,d} this verified negative fills its complementary prime-3 slot K(A)=3Z, J*=12Z, and the G2204/G1441 mixed count 2+2Val=2 everywhere. One may add the checked receipt to the **new** enlarged negative relation N' with verified transport; it does not prove original W emits a negative history or that old arithmetic ideal J_W alone already supplies the slot. A raw formula including the exact generated negative block as clause-aligned subformula is soundly negative by projection; more general transport needs checked actual implication preserving status semantics. Under G2220's separate certified branch cover, each branch may use either affine contradiction or this residue indicator; if all covered branches exclude d, their union is negative. Number of charts must be actually paid (e.g. logarithmic nonlinear quotient rank); no arbitrary source-coverage conclusion follows.

## 6. Verification

Thirteen standalone Lean named checks, four axiom-free, no sorryAx. Exact elementary coefficient recurrence equals binomial-parity by true count; doubled and odd/even recurrences and induction on digit j prove coefficient at 2^j equals **actual Nat.testBit of count for all inputs**. Explicit product-equality test, canonical ANF zero-function iff zero tree, Boolean monomial idempotence and coefficient cancellation are checked. Dense formal coefficient tree is uniqueness proof only; sparse implementation and degree arithmetic avoid materializing the exponential tree. Ward signed overlap identity and polynomial-time bound proved mathematically. Python uses actual G2212 affine graph routines and literal raw/Q codecs. Random consistent affine charts with all explicit root labels compare residue indicators to true counts, independently verify constant-residue overlap criterion and nonconstant exclusion; actual 6/7 linear form graph raw CNFs check every vertex assignment for multiple targets using unique gate extension; positive old-Q packets replay actual one-step historical machine. Exact count-chain controls exercise all small status words/target levels. No arbitrary hypothetical W execution or whole raw compiler Lean proof. All files local, no push/commit.

Finite replay: 150 consistent affine charts, 2,124 exact root labels, 11,333 status-affine evaluations, 2,100 residue indicators (1,026 identically zero, of which 691 had nonconstant attainable residue sets), 450 signed-overlap constant-residue checks. Actual six/seven distinct-form raw CNFs: 512 literal historical Val checks on all primary vertex tuples, 5 genuine positive full Q packets, 2 verified target-d=2 negative instances, all 36 pair-status independence checks, max raw length 66,609 bits. 4,096 unique count-wire level controls. Also 48 exact actual count-polynomial power recoveries over fixed prime extensions, using original precision; seven positive-support scalar aliases explicitly demonstrate why count zero mod p^s is not the receipt.
