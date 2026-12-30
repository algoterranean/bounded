# E1486 — Source-boundary signed normalization on coupled native witness calls, with inconsistent-cycle control

## E1486.1. Actual expanded nested diagram

Use E1470's original pinned constant-YES decision code Hyes, d=2, t=1, same legal one-variable tautology Ftaut. Four initial distinct complete (F,w) pairs have challenges ε, [true,true], [false], [true], so each separate genuinely verifying marked YES witness independently supplies one bit a,b,c,d. These are actual pair-specific Skolem values, not imaginary independent records for the same pair. All 16 first-stage combinations are legal, and all initial actual packed/clock/assignment checks pass. Physical trace/clock data remain unchanged when just the independent witness changes. Later calls use nested ifHead expressions on prior reply witnesses to choose actual Ftaut if an adjacent xor relation holds, otherwise the genuine unsatisfiable empty-clause Fno. All later calls have one fixed distinct challenge [false,false] and proposed genuine false-bit tautology reply; repeated pairs therefore agree exactly. Since the shared physical code returns YES regardless, the actual checker Q passes later call j exactly when the corresponding relation holds (wrong F makes required canonical trace/YES verification fail).

Set requested relation targets (r,s,t)=(0,1,0); dependencies couple overlapping witness pairs (a,b), (b,c), (c,d). The earlier challenges and later pairs prevent formula-only caching. NestedParity.lean proves exact actual flattening of all these nested calls, actual signature and inverse:

    u_1=a xor b xor r, u_2=b xor c xor s, u_3=c xor d xor t,
    (a,b,c,d) <-> (a,u_1,u_2,u_3).

It also proves three source suffix-bit flips (flip b,c,d; flip c,d; flip d) each toggle only their designated u_i, preserving other signatures and the whole admissible initial pair corpus. Closing parity telescopes a xor d through the three adjacent relations. The 8 Lean theorems are kernel checked (no axioms beyond propext/Quot.sound for actual flatten and table lookup; elementary parity proofs axiom-free). The original Q checker evaluates ten distinct concrete entries: 8 initial challenge/witness choices plus two possible later formula/reply combinations. A checked lookup theorem ensures these cached entries equal original Q, and actual flattening identifies the exact entry (not semantic cache by formula). Two full original diagram representative checks pass/fail as expected; a third checks an incompatible closing parity example and fails. Lean exports all 16 chain and all 16 closing-cycle rows, with actual Q flags and exact pair coherence, not guessed outcomes. Actual chain first-failure sizes 8,4,2; two genuine passing rows. The signed rule below is generated before reading these rows.

## E1486.2. General boundary-balanced signed rule: no search for a successful row

Let Ω be first-stage candidates with all earlier checks/coherence valid. Let u_j be actual source-local failure bits, and B_j={first failed remaining check j}. Define character χ_i(ω)=(-1)^{u_i(ω)}. The sufficient boundary assumptions are:

* Every χ_i sums to zero over Ω, by a source-defined first-stage preserving involution flipping it.
* On B_j, all earlier χ_i=+1 and χ_j=-1. For each i>j an involution preserving B_j flips χ_i, so its sum over B_j is zero.
* All potentially failing requirements have been included.

Each condition is about a local source transformation or a first-failure boundary; none refers to a selected successful candidate. In this parity-chain source the three suffix flips are verified actual independent witness changes; a flip of a future residual preserves all fixed earlier conditions. This is a stronger structural property than just equal numbers of syntactic source labels. In general only these aggregate character identities are needed; full inverse signature or calculating B_j sizes is unnecessary for the algebra below (though the present affine fixture provides both).

Use common two-site placement at distance1, Mat_6(Z), C=I_6, three mutually disjoint diagonal rank-2 projectors P_j. Choose p_j=2,3,5 and m=12. Construct coefficients solely from desired rank and prime precision,

    D_j=p_j^m P_j,
    C_j=C+Σ_{i<j}C_i−D_j,
    W(ω)=C+Σ_{i=1}^3 C_i χ_i(ω).

No product of all success flags, no weighting of a known successful row, no global checker lookup in the weight map. It is an affine sum of separate local source characters. The script computes all weights and tests the global suffix involutions before opening the independently checked native truth-table log. All weights nonzero in this actual example.

The global anchor X=Σ_Ω W=|Ω| C=16 I_6 is known by global cancellation. For each actual first-failure block, later characters vanish by boundary involution, so

    T_j=Σ_{B_j} W=|B_j|(C+Σ_{i<j}C_i−C_j)=|B_j| p_j^m P_j.

This proves rank≤2 and prime precision≥m without using any successful row or having to evaluate B_j membership globally. Actual values: diagonal pair32768 for T1, pair2125764 for T2, pair488281250 for T3; other entries0. In particular these signs/weights were not assigned by solving a previous actual feasibility test. Signed normalization is common to every local p.

## E1486.3. Simultaneous A1 type-discard on hypothetical all-failure sum

If there is no joint solution and every potential failure is one of B1,B2,B3, then X=T1+T2+T3. For N tensor copies, expand by type n=(n1,n2,n3), Σn=N; all ordered products of a type, not one representative. Supports disjoint since distinct P_j are orthogonal coordinate projectors, exact type rank 2^N multinomial(N;n) (zero blocks only reduce rank). At selected prime p_j, discard all types having n_j≥ceil(N/6). Each discarded product is divisible by p_j^{12 ceil(N/6)}. The retained integral approximation Y_{p_j,N} therefore agrees modulo that precision with X^⊗N under all-failure hypothesis. Rank bound

    K_N≤2^N Σ_{i<ceil(N/6)} binom(N,i) 2^(N−i).

For θ=2/5, i<N/6 in retained sum (including rounding), so

    K_N≤2^N θ^{−N/6}(2+θ)^N.

The exact inequality ((12/5)^6)/(2/5)<3^6 yields per-copy log rank strict <log6=F(X) (no large-dimension additive constants). This is the two-site log-rank functional and applies to its simultaneous A1 bound, as in ROOT1479 and Eto Def.5.2; no claims about arbitrary higher-order placed functionals. The total per-copy modular precision is 2 log(2·3·5)=2 log30>log96=log||X||_1, exact comparison 900>96. Each prime alone contributes less than this global L1 budget (p_j²<96). Thus simultaneous A1 contradicts all-failure. In two-site setting other determinant/counting arguments may be stronger; the use here is explicit type-discard calibration. It proves existence for this restricted source assuming the proved boundary properties, not ordinary PV independence. In fact the exact boundary moment identities with complete failure coverage already force positive mass by elementary counting: if S is successful set, global χ_i balance gives |B_i|=Σ_{j>i}|B_j|+|S|, and |Ω|=2^3 |S|. So there is no claim of an efficient new solution to arbitrary finite diagrams; this is a transparent source template for arithmetic normalization without locating an exceptional row.

## E1486.4. Calibration failure on an actual incompatible closing edge

Append a fourth later actual Q check requesting a xor d=0, while the three adjacent requests imply a xor d=1. This is a different real ground diagram using the same actual code, repeated exact challenge pairs and same signed rule. Lean actual controls show no successful row: previously accepted two candidates now fail the closing edge. Their weighted sum T4= X−T1−T2−T3 has full rational rank6 and min valuations (1,0,0) at (2,3,5). Its diagonal:

    (-32752,-32752,-2125748,-2125748,-488281234,-488281234).

The true all-failure expansion now has FOUR blocks; omitting T4 produces false modular congruences to the actual anchor. In any type-discard bound at our target b≈2N, the pure T4^⊗N type is retained, has rank6^N and defeats the required strict rank-gap estimate. Cancellation with other blocks might change actual summed rank, but no such cancellation is established by the boundary rule; it cannot prove infeasible diagram feasible. This is an explicit source-level negative control, not a contrived numerical obstruction. It also shows why local balancing of only finitely many easy checks is not enough if later nested constraints remain.

More generally if the boundary identity for later characters is imperfect, exact error is

    T_j=|B_j|D_j + Σ_{i>j} C_i Σ_{ω∈B_j} χ_i(ω),

plus any initial-character balance error in X. These actual boundary moments must be bounded or incorporated as extra tensor types; suppressing them by independent p-specific weight tuning breaks the common source. Strongest target is a source-derived arithmetic control of nonzero moments not reducible to exact combinatorial balancing; the affine fixture does not give it. The parent's arbitrary 3CNF embedding shows why generic finite compatibility is hard even when actual physical records are trivial.

## E1486.5. Reproducibility and checked scope

NestedParity.lean: 8 named Lean theorems. Actual controls: 10 original Q entries per table, 3 full source verifier cases, 32 actual flattened candidate rows across valid chain/incompatible cycle, all coherence checks. signed.py verifies 384 genuine suffix boundary controls across all eight relation targets; exact source-block sums and 657 type/prime category checks for N=1..9, exact strict rational rank bound and budget, inconsistent closure failure. signed_model.json includes independently checked source rows, common affine signed weights, coefficients, anchor and actual failure blocks. Existing pinned Lean cache replay and fresh Python passed, no full fresh dependency clean build (script provided). No remote changes, no full ordinary object-theory proof, no new independence result.
