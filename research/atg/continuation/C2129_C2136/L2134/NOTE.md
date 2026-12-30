# L2134 — Fingerprint-only reserves plus untouched coefficient pivots: PH-only history tolerance without total touched-block bound

## 1. Result and independent audit

ROOT2127 §§4.1–4.4 hidden marked-polynomial fingerprint, actual bounded code, and reserve-copy hybrid are mathematically sound under the verified total compact forecast and menu dependency assumptions. The collision list must be fixed by a truthful hypothetical teacher using public seeds, actual allowed menu values and compatible genuine witnesses **before** latent fingerprint/sign replacements; no guarantee for keys selected after seeing a hypothetical fingerprint. The actual public seed bytes are visible, not actual hard evaluator outputs. Reserve choice is external and invisible; the touched set of the truthful path must be independent of it. When testing one reserved seed, all allowed menu dependencies avoid **all** reserved blocks, so their actual values are constants of the nonuniform restriction. Forecast eligibility must not require inaccessible authentication of a reserved hard block. The original actual Q lift, not hypothetical arbitrary expensive records, remains essential.

A calibration subtlety: total touched bound ℓ must genuinely hold for the actual replicated family. Merely extracting fixed FP complexity in literal code length does not provide a self-consistent ℓ because the literal code embeds (ℓ+1)polylog(B) seeds; a compact source can cheaply inspect every coordinate. ROOT2127's code-size self-consistency for key length B is sound when transducer implementation, retained metadata/witness sizes and exponents are fixed across the chosen family, and ℓ is not circular through replica count/code length. A fixed polynomial exponent independent of B tuning alone does not guarantee that last observation cardinal premise.

This note removes the **total touched-block bound** completely for a broader checked source condition. Reserve one copy only per fingerprint-bit group (t=O(log d)); after a uniform hypothetical fingerprint has collision-free distinct keys, correct ≤r untouched coefficient pivots using L2126's exact rank. Fingerprint reserve avoidance may be polynomially likely even if the source reads nearly every coefficient group and many fingerprint copies. No need choose replica count larger than observed total or reserve every polylog coefficient group. Works with actual expensive dependency-tagged trace menus, and L2126 restricted address dictionaries if their polynomial image certificate covers these hypothetical reserved-fingerprint paths.

Under PH noncollapse alone a universally winning finite ordinary original-D source cannot have this verified forecast class on inverse-polynomial seed mass. The new condition is genuinely weaker on observed-block sets and resolves the touched-count circularity for this class; it is not automatically true of arbitrary actual physical history reads and does not establish unrestricted PV₁ independence or a D-positive model.

## 2. Candidate and actual clock

Use ROOT2127's fixed polynomial key cap B=d^b, field K=GF(2^t), 2^t≥2r²(B+1), t=ceil(log₂(2r²(B+1))). The marked polynomial for key x of length n is

    p_x(X)=X^n + Σ_{i<n} x_i X^i.

Distinct bounded strings give distinct polynomials, including unequal lengths and empty word; difference degree≤B and nonzero. For fixed distinct keys x_1,...,x_k, k≤r, uniform a∈K gives collision probability ≤binom(k,2)B/2^t≤1/2 by field root bound. Actual normalized descriptor is ordinary FP SAT-polarity-preserving with genuine marked witness lift, as prior. Forecast must cheaply compute/read the actual normalized key bits with charged length bound or provide verified exact fingerprint evaluation; no free access to an exponentially long symbolic word.

Uniform field construction poses no issue: take checked irreducible binary polynomial of degree t, found externally by enumerating at most 2^t monic candidates and testing irreducibility via repeated-squaring Frobenius/gcd (or direct finite trial factors). Store only O(t) bits of modulus in actual code, no large lookup table. Horner field evaluation is ordinary polynomial in key length and t; construction may cost polynomial in B externally but actual code size and per-host evaluation do not embed its work. This is sufficient for choosing actual standard candidate families, not a new full native compiled table.

Let q=Σ_{j≤r−1}binom(t,j)=poly(log d) be number of squarefree monomials M of degree≤r−1 on field element's t-bit coordinates. Sign at key x is M(p_x(a))·c, with latent vector c of q coefficient bits. Use independent hard seed copies: h_f≥1 copies per fingerprint bit, h_c≥1 per coefficient bit, each fixed polynomial in d (can take **2** for both). Actual copy bits are h_m(s_i), each latent bit xor of all its group copies. Number fingerprint blocks N_f=t h_f and coefficient blocks N_c=q h_c, actual code contains all public seeds. Pick d=m² as prior, physical sign evaluation/replay costs poly(d,|F|)2^{O(m)} and fits genuine inclusive (|F|+2)^d eventually. Fixed known/guard branches as before; too-long key outside eligible coverage. All hard seeds publicly inspectible. Actual full h evaluator histories can expose any hard outputs; verified forecast restricts observation use.

No requirement h_f or h_c grow with number of trace reads or argument size. Constant h gives code size O(m polylog B) up to fixed compiler polynomial, so ROOT2127's self-consistent key cap for fixed uniformly polynomial compact transducer and charged format still applies. If source retains original huge raw witness not bounded by actual polynomial metadata, needs checked bound as before.

## 3. Forecast observations and new exact reserve/rank condition

Retain ROOT2119/ROOT2127 verified total cheap counterfactual compact transducer. It knows actual public seeds/e/u, previous assumed queried signs, compatible compact YES witness data and genuine actual expensive observations allowed by source certificate. For each such observation tag A explicit finite set of hard blocks on which its actual expensive value depends; can be nonlinear, joint across multiple blocks, and selected adaptively via ordinary computations. Dependency must truly exclude untagged seeds beyond cheap index selection. Include actual packet lift, marker/width, NO submitted-invalid, coherent repeats and true-sign witness availability. All observed data, certificate bits and predictor operations paid polynomial in d in one-block restrictions (fixed menus or L2126 restricted address table, specified below). No actual untouched hard-bit/evaluator dependency outside allowed tag/read protocol. E(s) public-input eligible seed event (FP/NP paid), or globally sound forecast with eligibility independently covered; cannot demand expensive pivot block certification.

For fixed eligible public seed tuple s, follow an external truthful hypothetical teacher using ambient truth for each queried normalized key, actual expensive declared trace menu/read values, and some deterministic compatible actual marked witnesses (tie rule using visible data). This is not an efficient algorithm. The explicit path exists by totality, chooses ≤r distinct unresolved keys X_s and desired truth signs t_s. Let T_f,T_c be the union of **expensive dependency tags** of this path, split fingerprint vs coefficient copy coordinates. Known cheap public fields not counted. This fixed path can depend arbitrarily on actual public seeds and actual declared expensive values. It does **not** depend on the external random reserve choice or replacement values, as long as corrections do not alter any allowed read values or the assumed signs on that path. That is the only conditional-independence needed.

For each fingerprint group j∈[t], let u_j be number of its copies outside T_f. Define

    p_f(s)=∏_{j=1}^t (u_j/h_f).

Exactly the probability that independent uniform reserve choice of one fingerprint copy in every group avoids all touched fingerprint copies. This is a multiplicative "unread reserve" budget, no total bound on touched blocks. If every group leaves at least fraction α>0, then p_f≥α^t≥d^{-C} for fixed α and b,r. More generally require Σ_j log₂(h_f/u_j)=O(log d) (zero u gives p_f=0). Even h_f=2 with one unread per group gives p_f=2^(−t), polynomially small. A source can observe one copy in every fingerprint group and nearly all coefficient copies, violating any replication cardinal bound h−1.

For field point a, form rows of M(p_{x}(a)) for distinct original keys x∈X_s and expand each across coefficient group copies. Let r_s(a) denote their rank restricted to coefficient copy coordinates outside T_c. Define

    rho(s)=Pr_uniform a [all distinct original keys collision-free
                         AND r_s(a)=|X_s|].

Assume quantitative coverage

    E_s[ 1_E(s) p_f(s) rho(s) ] ≥ d^{−C}

for some fixed C on sufficiently large relevant scales. A simple structural sufficient condition is Pr(E)≥d^{-C0}, each fingerprint group leaves fixed positive fraction unread, and every coefficient monomial group has ≥1 untouched copy; then rho≥1/2 by marked fingerprint collision bound and monomial interpolation. More flexible exact rank condition as L2126: for enough field points a, untouched coefficient columns still span k independent rows. E.g. a separating set of ≤k−1 fingerprint coordinates for queried values with one untouched copy per monomial on those coordinates suffices. No global count of T_f or T_c required, and touched sets may depend on actual seeds, witnesses, and prior observations. This is a real source condition, not a consequence of arbitrary FP or PH.

## 4. Hybrid on fingerprint reserves only; pivot correction after collision test

Choose external independent reserve index R_j in each fingerprint group (NOT coefficient groups), and let R denote these t reserved block indices. Literal e contains no R. On fixed eligible s, probability R avoids T_f exactly p_f(s), irrespective of T_c. We retain actual nonreserved hard outputs, replace only these t reserved hard copies by independent uniform bits v. Conditional on s,R, latent fingerprint point a becomes uniform K by independent xor with fixed nonreserved copies. The fixed external truthful path therefore sees collision-free/rank-good point with probability rho(s) on an avoiding reserve choice. Its original expensive reads are untouched by these fingerprint reserves.

On such a good (s,R,v), coefficient evaluation matrix A has full row rank k on untouched coefficient columns. Choose k pivot copies J among those columns and solve the unique corrected values b matching truthful sign vector t_s with all other actual coefficient copies unchanged. J size≤r, disjoint from T_c and R. No need preselect coefficient reserves, randomize all coefficient groups, or match every observed coefficient value. All allowed expensive dependencies on path avoid R∪J, so reads remain equal actual values; sign corrections realize every truthful query including repeats; compact path lifts on actual match.

For fixed R,J,b define P_R,J,b(s,v) as NP-in-restrictions existence of a locally feasible compact complete path:
- eligible E; fingerprint defined by actual nonreserved outputs and supplied reserve bits v; coefficients defined by actual nonpivots and corrected b on J;
- queried signs via actual normalized-key marked polynomial fingerprint and monomial dot product using those vectors;
- allow only expensive reads with dependency tags disjoint from R∪J, using actual trace read values; reject other requests;
- genuine local Q feasibility (not coNP verification of every negative raw), coherent fields/repeats and all key/certificate bounds from forecast.

No claim P globally NP from seeds alone (real expensive nonpivot bits and trace reads). In any one-block restriction of a reserved fingerprint seed or a coefficient pivot seed, fix every other public seed, actual nonpivot output and other hypothetical bits. Allowed trace values then fixed functions of tag/address independent of varied seed, since every tag avoids R∪J. Require explicit polynomial menu of actual values or L2126 one-restriction polynomial address-image dictionary covering **all hypothetical prefixes relevant to P**, including random fingerprint v and corrected coefficient b. This yields ordinary polynomial-size NP restricted predicate. If address menu only covers actual histories at original fingerprint, not hypothetical reserve replacements, this proof does not apply. Eligibility check cannot authenticate any varied inaccessible block.

Every good (s,R,v) gives one such P true by pivot construction. Therefore

    Pr_{s,R,v}(⋃_{J,b} P_R,J,b(s,v))
         ≥ E_s[1_E p_f rho].

Union over at most (2N_c+2)^r choices of J,b, polynomial (q polylog and h_c polynomial). We average actual reserve choice distribution, not enumerate h_f^t choices; its size may be quasipolynomial and need not be traversed by predictor.

## 5. Upper bound under universal winner

Let V_actual(s,R) be actual reserved hard outputs, and Match_J,b(s) all actual coefficient pivot copies equal b. Universal winner implies

    P_R,J,b(s,V_actual) ∧ Match_J,b(s) = false

because then actual latent fingerprint and coefficient vector equal the whole true code, all observed values actual, and forecast lift yields genuine full passing Q.

For fixed R,J,b, consider event P∧Match. Hybrid replace t fingerprint reserved bits one at a time by independent uniform bits v, fixing other seed blocks and other bits. Match_J,b remains fixed in each restriction since coefficient blocks distinct from fingerprint reserves. Two substituted-bit predicates B_0,B_1 are ordinary NP with charged polynomial-size circuits as §4. ROOT2087 discrepancy |Δ(A)|≤η gives replacement mass discrepancy Δ(B_1)−Δ(B_0), absolute ≤2η. Averaging and telescoping:

    Pr_{s,v uniform}[P_R,J,b(s,v) ∧ Match_J,b(s)] ≤ 2tη.

Now fix uniform hypothetical fingerprint bits v (independent of all seeds) and R. Match k=|J|≤r coefficient pivot hard outputs one by one. For each match i, varying only s_i, all other actual seeds and hard outputs, previously matched pivot tests and v fixed. P_R,J,b substitutes b on J and rejects any read touching J or R; hence is NP in this restriction. One-bit matching inequality p_l≥p_{l−1}/2−η (average restrictions) gives

    Pr_{s,v}[P∧Match] ≥ 2^{−k} Pr_{s,v}[P] − 2η.

Combine to obtain, uniformly in R,J,b,

    Pr_{s,v}[P_R,J,b] ≤ 2^{r+1}(t+1)η.

Average R, then union over coefficient pivot patterns. Every universally winning W in this typed forecast setting must obey

    E_s[1_E p_f rho] ≤ 2^{r+1}(t+1)(2N_c+2)^r η.

No union over all leakage patterns or fingerprint reserve choices, no requirement no trace read in all coefficient groups, no hard evaluator computation inside restricted NP tests. This combines ROOT2127's hidden fingerprint with exact rank reserve and conditional trace advice, using hybrid for t=O(log d) bits and small coefficient pivot matching, rather than treating the full latent vector uniformly when that would resample observed coefficient groups.

## 6. PH-only hardness and boundary

Standard PH noncollapse ⇒ NP⊄coNP/poly (Yap primary 1983, L2110/ROOT2119). A fixed language in NP outside coNP/poly padded into E has for every fixed κ arbitrarily large input lengths with SV nondeterministic circuit complexity >m^κ. Shaltiel–Umans explicit amplification at those lengths (Theorem 7.1 author manuscript; ROOT2087 exact audit) gives actual uniformly evaluated h_m, O(m) seed, 2^{O(m)} eval, NP/coNP threshold≥m^{cκ}, η≤m^{−cκ}. Take d=m². N_c polynomial d, t=O(log d), all restricted NP circuits polynomial d by checked forecast/table bounds. Choose fixed κ strong enough relative to all actual verified exponents and inverse-polynomial coverage mass (must not tune against uncontrolled κ-dependent exponent). On infinitely many good m the winning bound contradicts coverage. PH noncollapse alone sufficient for this expanded verified source class.

The new reserve/rank criterion tolerates nearly all observed coefficient groups as long as untouched columns span actual queried keys after enough fingerprint points. For h_f=h_c=2 and one unread copy of each group, coverage p_f rho ≥2^{−t−1}, polynomial despite touching half of all N blocks and far exceeding old h−1 budget. If all fingerprint copies in a group are observed, or the product probability is quasipolynomially tiny, or untouched coefficient matrix loses rank at every good a, no conclusion. Source could deliberately extract whole latent fingerprint or inspect dense hard trace aggregates; no generic ordinary W factorization has been established. Exact actual block/dependency projection, total compact counterfactual semantics, cheap conditional address/cardinality or access-circuit proof remain central. No broad ordinary D or internal-vs-exterior exponent transfer result is implied. Original D uses actual unary internal degree and actual physical histories throughout.

## 7. Verification

Five local Lean declarations check dependency-tag equality, exact hybrid discrepancy and addition, pivot matching recurrence, product lower bound. No sorryAx. Python verifies actual marked historical CNF truth and exact finite GF(2^t) irreducibility, marked-polynomial fingerprints, reserve products, rank-good coefficient corrections and finite hybrid/match inequalities: 40 actual raw lists, 40,960 field points (40,576 collision-free), 240 untouched pivot corrections, 40 massive-touch cases beyond copy count, 27,552 unchanged touched coefficients, 100 hybrid/matching tables, 120 actual marked SAT tests. Physical native compiler for hard evaluator/forecast and PH hardness external as ROOT2127; these diagnostics are not evidence of a generic source factorization. No commit/push.
