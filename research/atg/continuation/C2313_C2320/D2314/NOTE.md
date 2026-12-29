# D2314 — Proof-local integer-valued count annihilators and calibrated adelic degree/denominator cost

## 1. Actual proof source and scope

Use ROOT2311's ordinary actual 3CNF normalization of every native query in ROOT2303's sequential catalogue against a hypothetical winning fixed finite KPT learner W of historical ordinary D. True original challenges forward-lift to genuine canonical marked assignments, and a genuine NO tests every stored canonical witness. This forces, across arbitrary finite restart length N, literal error count array c of integer entries, with diagonal c_ii=0 and lower c_ij>0 (j<i). The count is exactly $(m_i-\ell_j)^2$ plus number of violated distinct non-taut normalized clauses after padding the witness to the common coordinate width. Width mismatch prevents false hits. ROOT2311 gives shared integral degree-three count feature width/rank r and explicit polynomial height in maximum raw width; no uniform bound on that width in N or proof length is inferred. We work with this **actual count source** rather than assume arbitrary proof-generated Val has low rank. For row i let S_i be the finite set of distinct actual prior failed counts. No assumptions on crossed upper counts.

## 2. Modular local filters with no actual pairing defect

For prime p and nonnegative integer t, coefficient extraction in

    (1+X)^t ≡ product_v (1+X^(p^v))^(digit_v(t)) mod p

gives Lucas' digit identity $\binom{t}{p^v}\equiv\operatorname{digit}_v(t)\pmod p$. Let V_i(p)={v_p(t):t∈S_i}, using positive t. Define the rational polynomial

$$f_{i,p}(t)=\prod_{v\in V_i(p)}\left(1-\binom{t}{p^v}^{p-1}\right).$$

Empty product is 1. This is integer-valued on every nonnegative integer, has f(0)=1, and kills every t∈S_i mod p because the least nonzero p-digit at v_p(t) makes the corresponding factor zero by Fermat. Degree ≤(p−1)Σ_{v∈V_i(p)}p^v. In particular arbitrarily many *distinct* positive failure counts can be killed by degree p−1 when they are all p-units. For p=2 exactly linear. This differs from ROOT2311's rational exact root filter that normally charges each distinct count; modular annihilation suffices for nonsingular triangular source.

**Exact minimum degree in the integer-valued class.** Every rational polynomial f of degree ≤d integer-valued on all nonnegative integers has unique Newton form $f(t)=\sum_{k=0}^{d}a_k\binom{t}{k}$ with integer $a_k=\Delta^k f(0)$ (forward differences). Conversely integer coefficients ensure integer-valuedness. After normalizing f(0) to residue 1 (multiply by integer inverse of its nonzero residue), feasibility at any actual S reduces EXACTLY to a finite linear system over F_p:

    for t∈S: Σ_{k=1}^d a_k binom(t,k) = −1 (mod p).

Thus the minimum degree d_i(p) is computable externally by the first feasible degree, comparing coefficient-column rank with augmented rank. It is at most max(S_i) by finite Newton interpolation with consecutive values 1,0,…,0, and at most the digit bound above. No efficiency claimed in binary magnitude of counts; this is an exact proof-local finite invariant. For S empty d=0. This is minimum only within *integer-valued* polynomials, not arbitrary rational filters supported on a smaller actual count set. For any t∈S with v_p(t)=v and d<p^v, the identity above gives binom(t,k)=0 mod p for all 1≤k≤d, so f(t)≡f(0), impossible. Thus d_i(p)≥max_{t∈S}p^{v_p(t)}. ROOT2311's consecutive S={1,…,m} finite-difference barrier applies even arbitrary rational polynomials with required residues, so minimum degree exactly m in this case. These are exact opposing regimes, not a conjecture of generic small degree.

**One shared adelic filter.** For finitely many primes P, choose minimum degree Newton coefficient lists for each p, with constant a0=1, pad to d_i=max_p d_i(p). Apply CRT independently to each coefficient residue; a0 remains 1 and all new coefficients integers. A single rational polynomial f_i integer-valued on every nonnegative integer now has f_i(0)=1 and f_i(t)≡0 mod every p∈P for all actual t∈S_i. No need multiply the separate polynomials (which adds degrees), and no unrelated per-prime matrix. The same matrix B_ij=f_i(c_ij) is integral, upper arbitrary integer, diagonal1 and lower divisible by every p∈P. In the D2306 pairing lattice its actual defect Δ=1 since every row/column pairing integral. Formal binomial polynomial coefficients may contain large factorial denominators; these cancel on all actual counts. It is incorrect to charge those formal denominators as a lower bound on actual shared Δ. A proof compiler still must pay real coefficient representations if it generates them, but for rank/defect existence that cancellation is exact.

Because c factors in r rational coordinates, each row f_i(u_i·v_j) of degree≤K factors through the same monomial descriptor space of dimension binom(r+K,K). Restrict to rows i with d_i≤K and matching columns. The integral triangular residue matrix is nonsingular modulo every p∈P and hence over Q. We therefore obtain the exact graded necessity

$$\boxed{\#\{i: \max_{p\in P}d_i(p)\le K\}\le\binom{r+K}{K}.}$$

In fact one may choose one p to derive the potentially stronger one-place bound for #rows with d_i(p)≤K; the common variant ensures actual shared adelic phase and Δ=1. This is a concrete proof-source extraction of a kernel when actual modular degree is suitably low, not proof that every ordinary W has bounded degree or count rank as N grows. A uniformly bounded r and d at a fixed prime would rule out winning W by arbitrarily long genuine restarts; a more general sublinear graded fit suffices. The prior bare and periodic portfolio compiler escapes persist; finite interaction count does not by itself force modular failure distributions to be simple.

## 3. Exact *paid* tradeoff for arbitrary rational filters when actual calibration exists

The integer-valued restriction above is avoidable, at a precisely measurable cost, when the source row actually exposes enough counts. Let f_i be ANY rational polynomial of degree d≥1 satisfying f_i(0) p-unit and f_i(t)∈pR for some actual prior positive error t, R=Z_(p), v=v_p(t). Suppose actual crossed entries in the same row include each calibration count 0,1,…,d. Let h≥0 be the maximum negative p-valuation among those **actual** calibration entries f_i(k), truncated below at zero. This is not a demand on unobserved evaluations. Newton coefficients a_k=Δ^k f_i(0) are integer signed combinations of the calibrated values, so v_p(a_k)≥−h.

For k≥1 with k≤t, the integer identity

    k binom(t,k) = t binom(t−1,k−1)

implies $v_p(\binom{t}{k})\ge v-v_p(k)\ge v-\lfloor\log_p d\rfloor$ for k≤d; for k>t the binomial term is zero. Thus if h<v−floor(log_p d), every nonconstant Newton term is in pR. This contradicts f_i(t)−f_i(0) being a unit. We have the exact necessary tradeoff

$$\boxed{v\le h+\lfloor\log_p d\rfloor,\quad d p^h\ge p^v.}$$

The first discrete inequality implies the second; equivalently h≥max(0,v−floor(log_p d)). For integer-valued f the charge h=0 recovers prior lower bound d≥p^v. The bound also holds if calibration values are only certified p-integral up to h, without literal complete 0…d coverage; one needs an actual proof of that coefficient budget rather than assume it.

Connect to D2306: for the same actual rational matrix B (arbitrary upper entries), its pairing defect Δ_B clears all entries because every generator v_j class in (V+U*)/U* has order dividing Δ_B; then Δ_B v_j∈U*. Accordingly h≤v_p(Δ_B). For each p take e_p equal to maximum of max(0,v_p(t)−floor(log_p d_i)) over rows and tested earlier failures t with the above actual calibration at that prime. Then

$$\prod_{p\in P}p^{e_p}\mid\Delta_B.$$

This is a genuine common denominator charge from **actual calibrated source entries**, not per-prime unrelated coefficient heights or fictitious unobserved counts. It complements the D2306 aggregate r+v_p(Δ_B) bound with degree information. It does not permit multiplying rowwise charges at one prime without proving lattice independence of those charged directions.

Sharp local calibration: f(t)=1−t/p^v, d=1, prior count p^v maps zero, diagonal1, actual calibrated count1 has denominator p^v. For two primes use t=2^v3^s and same f(t)=1−t/(2^v3^s), exact simultaneous cost. A genuine normalized row of t unit clauses forcing all variables positive has actual witness columns of same width with each count 0,…,t, so calibration is not artificial numerology. Across this one-row full count block Δ_B exactly t. If one retains ONLY actual count0 and count t, the same rational polynomial has integral evaluated entries, actual Δ=1. This explicit cancellation shows why an arbitrary rational row-filter's denominator cannot be charged from its formal coefficients alone; calibration or direct coefficient evidence is essential. On hypothetical chronological proof-generated sources no such full calibration is automatic; current result tells exactly what extra actual observations are needed.

## 4. Verified control scope

Exact modular linear systems and Lucas digit identities for actual integer counts, exact rational Newton evaluations and calibrated degree/denominator cost, genuine historical labeled raw Val controls. We rerun D2298's actual historical native proof-catalogue sequence and retrieve earlier genuine YES assignment packets, normalize its actual canonical raw core via ROOT2311's literal normalization and transport, check all crossed Val against counts, and construct one shared CRT lift on these actual rows. This is a finite diagnostic not a winning universal W. An independent literal normalized unit-clause family has distinct prior counts 1 mod 6 (each stage one fresh required marker plus six per prior stage), showing shared p=2,3 minimum degrees exactly one on noninitial rows even as exact root-degree grows: actual raw Val verifies every cross. This latter fixture uses raw Val only, not full native packets. A genuine 12-unit row calibrates every count and tests denominator tradeoff on arbitrary rational Newton filters. Lean checks local residue/CRT-transfer and arithmetic lemmas, not full Lucas theorem, HNF, proof-source extraction or general complexity conclusions (these are mathematical arguments). No conventional independence result, no push.

Final exact replay: 180 minimum-filter/consecutive and Lucas test sets; reran 3 actual historical NO and 3 actual promoted YES packets (1,684,426 total packet bits, 18 raw/canonical crossed Val checks); actual normalized counts [[0,0,0],[1,0,0],[2,1,0]], shared CRT integral lift [[1,1,1],[30,1,1],[60,30,1]] with unit diagonal at 2,3,5. Six genuine sparse-count 3CNF rows and 36 crossed Val checks have exact minimum degrees 1 at p=2,3 on noninitial rows, despite count varieties 1…5. Actual 12-unit row yielded 3,620 successful exact rational calibrated denominator tradeoff tests, plus t=8,9,12 common-denominator sharp and no-calibration cases. Seven Lean local declarations, one axiom-free, no sorryAx.
