# G1433 — Actual terminal-prefix multiplicity tensors, adelic deficits and prime-power amplification

Patrick's request is to use arithmetic tensor geometry on the **actual ordinary KPT source problem**, including tensor powers, genuine local precision savings, uniform global comparison, and per-copy limits. We construct a tensor directly from the bounded genuine terminal relation of R1427. Its integral coefficients count actual canonical successful prefixes; no SAT-dependent arbitrary weighting of entries is used. R1427's intrinsic terminal polarity supplies a nontrivial exact three-site block decomposition. For this tensor the ADL functionals can be calculated explicitly, and congruent prime-wise smaller-value approximants arise by truncating the tensor-power distribution of prefix valuations. The resulting global bound is exact and automatically compatible with multiplicity entropy. This identifies both a meaningful source-specific arithmetic quantity and why the present product comparison alone cannot produce the desired coNP/PH contradiction. No additional conjecture invoked and no conventional independence theorem claimed.

Primary comparisons read: [OpenAI ADL, Theorem A.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf), especially scalar rule, finite/infinite-place direct sum rules and (3); [OpenAI EUC, Theorem 1.1 and §2.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026/paper.pdf), spectral prices; [OpenAI ATG, Definition 5.1](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Arithmetic-tensor-geometry-December-11-2026/paper.pdf), exact two-error dyadic preorder; [Eto v1](https://arxiv.org/abs/2612.39031v1), §§5–6 and previous LIT_Eto/GEOMETRY.md §7. Primary manuscripts' existence claims are cited as such, not independently proved here. For our explicitly block-diagonal rational tensors, the stated local/direct-sum values actually determine every candidate functional obeying those rules, and the numerical global comparison below follows by an elementary entropy/product-formula calculation. Thus we need not assume a general adelic existence theorem to prove the numerical bound in this special class.

## G1433.1 — Actual bounded terminal-prefix incidence and arithmetic multiplicity

As R1427, suppose a fixed universally winning ordinary FP source W of r rounds for literal original Q (genuine native first-terminal history, actual original clock, separate valid YES assignment) exists. Use a designated actual physically total compiler family C(a)=(e,u), not necessarily absolute NO-safe. Fix any finite public bounds on admissible a and on the **explicit genuine canonical successful prefix of r−1 rounds**. For definiteness choose exactly one canonical lossless encoding of the tuple (a,z_<r), counting each such finite tuple only once, and keep only admissible total code parameters and genuinely passing prior replies, with repeated-pair consistency. These finite domains can include a fixed actual code as a special case. The input sizes can be polynomially bounded in some n as in R1427 where an FP compiler-admissibility guarantee is available; for the mathematical tensor formulas below only finiteness and genuine physical totality matter. We do not assume enumerating the actual prefix set is FP. Let h denote one accepted tuple. Deterministic actual W assigns h a final exact raw key F(h) and actual submitted challenge w(h).

Define the bit b(h)=Val(F(h),w(h)). By R1427.1, because there is genuine final physical totality and W forbids a completely successful transcript,

    b(h)=SAT(F(h)) in the ordinary standard structure.

If real NO and invalid w, final original Q would pass; if real YES and satisfiable F, append a genuine assignment to the actual physical record to pass. Consequently a fixed raw key F reached by many different compiler/prefix tuples has the SAME bit b(F), not merely the same submitted assignment or same history. This remains true across the finite family of actual physically total native codes. If no prefix reaches F, it has no bit in this partial relation; absence is not a certificate that F is negative.

Let K be the finite set of actually reached exact raw keys, assume K nonempty (otherwise there is no tensor here), and for F∈K define the positive integer

    N_F = #{ genuine bounded canonical prefixes h with F(h)=F }.

The counts are genuine multiplicity, not guessed coefficient weights. In particular a distinct valid earlier teacher assignment gives a distinct genuine canonical prior YES record even when its physical part is identical. To see the integer tensor concretely, define actual incidence matrix M_{Fh}=1 if h reaches F, 0 otherwise. Every accepted column has 1 in exactly one row. Thus the integer Gram matrix MMᵀ has diagonal entries N_F and zero off diagonal. Grouping columns by their final b gives incidence M_b and diagonal N_F restricted to K_b={F:b(F)=b}. By uniqueness the two polarity groups have disjoint raw-key supports. Equivalently one can contract two identical incidence tensors over the prefix alphabet, retaining a separate polarity leg from one of them. The resulting source-specific three-leg integral tensor is

    T = Σ_{F∈K} N_F e_F(a) ⊗ e_F(a′) ⊗ e_{b(F)}(c).

It has two genuine key-copy legs and one explicit final polarity leg. Place a,a′ at distinct points separated by d>0, and c at a third point; let w be the mean width of their sites (half convex-hull perimeter), so w≥d. Keep all these sites fixed under tensor powers. If c is off the segment, w>d and the polarity-index separation affects the geometry. The raw coefficient-array norms are

    ||T||₁=Σ_F N_F = total qualifying bounded prefixes,
    ||T||₂²=Σ_F N_F².

This is an exact integer contraction of a Boolean verifier incidence tensor (the verifier is the actual R1427 relation); counting and contracting may be exponentially costly in the public bound. We make no illicit assumption that an exponentially wide conceptual row/column set is a compact ordinary input to a deterministic algorithm. Restricted to exact raw keys; grouping witness-equivalent descriptors requires separately verified transport. If no successful prefix is known, nonemptiness of K itself remains an existential issue.

## G1433.2 — Exact geometric and all-place values determined by genuine polarity/multiplicity

Put k_b=|K_b|, omit empty groups, k=|K| and α=d/w∈(0,1]. Because the actual terminal polarity is single-valued, T is the direct sum over b of the diagonal matrices D_b=diag(N_F:F∈K_b) on sites a,a′ with a trivial leg at c. There are no shared key rows between the blocks. This is exactly the direct-sum distinction that would fail for a multi-valued raw-key polarity relation. Any geometric H with the stated EUC/ADL rules has H(D_b)=d log k_b (nonzero rational diagonal weights can be changed by local rational maps, and two sites have matrix-rank value). Direct sum on the three sites has scale w, hence

    H(T) = w log Z,     Z=Σ_b k_b^α.

For the same tensor and any λ>0, a finite-place tensor functional P_p as in ADL Theorem A.1(2), or as in the local-valued-field formulation of Eto, is completely determined here. Indeed at two sites D_b is the direct sum of nonzero scalar tensors, each local value λ log |N_F|_p; scalar multiplication scale and direct sum rule d at finite places give P_p(D_b)=d log Σ_{F∈K_b} p^{−λ v_p(N_F)/d}. Outer direct sum scale w gives

    P_p(T) = w log Σ_b (Σ_{F∈K_b} p^{−λ v_p(N_F)/d})^{d/w}.

For the archimedean place, use ADL's finite coefficient norm/Frobenius archimedean norm convention and the archimedean direct-sum scale W(S)+λ/2. Write d_λ=d+λ/2, w_λ=w+λ/2. Scalar local value λ log N_F, so

    P_∞(T) = w_λ log Σ_b (Σ_{F∈K_b} N_F^{λ/d_λ})^{d_λ/w_λ}.

These formulas follow from the explicit block direct-sum structure, not from assuming a general formula for multi-site spectral values. Padding each block by one-dimensional legs leaves values unchanged. If use ADL's totally imaginary number field, our coefficients are rational: all local absolute values extend their rational places, formulas agree across places above each rational p/∞ and normalized weights sum to one. Hence taking their expected values under ADL distributions makes no difference for this tensor. For primes not dividing any N_F, P_p(T)=H(T). For integral T all finite deficits Δ_p=H−P_p≥0.

The geometry alone already sees a real distinction. Remove third polarity leg by mapping both its labels to a common scalar; this is an integral local restriction to D=diag(N_F). H(D)=d log k. If both polarity groups nonempty and c off the segment, concavity for α<1 gives H(T)>H(D); if one group empty or w=d, equality. Thus three-site placement detects the presence of both reachable labels, and this gap amplifies exactly under tensor powers. However it is unchanged by relabeling individual keys within either group, and even swapping the group labels. It is not a decision of SAT on an arbitrary unspecified raw key. The following deficit calculation makes that limitation more quantitative.

## G1433.3 — Entropic form of the complete global-local inequality; exact bound on actual prefix multiplicity

For a probability distribution q on K let B=b(F) be the induced random polarity, Ent denote ordinary Shannon entropy (natural logarithms), and define

    Ψ(q)= d Ent_q(F|B) + w Ent_q(B).

Let L_p(F)=v_p(N_F) log p. The elementary soft-sum variational equality `s log Σ_i exp(a_i/s) = max_r [Σ_i r_i a_i+s Ent(r)]` applied first within each block and then to the blocks gives the exact expressions

    H(T)    = max_q Ψ(q),
    P_p(T)  = max_q [Ψ(q) − λ E_q L_p],
    P_∞(T)  = max_q [Ψ(q) + (λ/2) Ent(q) + λ E_q log N_F].

For the last equality use Ent(q)=Ent(F|B)+Ent(B). The H-maximizing q=q_* is unique, with block law π_b=k_b^α/Z and uniform keys within each block, q_*(F)=π_b/k_b. (Strict concavity since d,w>0; direct formulas supply the same optimizer.) This is a *placement-dependent* weighting of actual reachable keys, not an arbitrary weight placed on coefficients.

At each finite place evaluate its variational objective at the same q_* to obtain Δ_p≤λ E_{q_*}L_p. Summing over primes, the ordinary exact factorization of each positive integer N_F gives

    Σ_p E_{q_*} L_p = E_{q_*} log N_F =: μ.

At infinity evaluate its objective at q_* to obtain `P_∞−H ≥ λ μ + (λ/2)Ent(q_*)`. Combining, the full weighted ADL product expression satisfies the stronger inequality

    Σ_v (P_v(T)−H(T)) ≥ (λ/2) Ent(q_*).

Only finitely many nonzero finite terms; rational-place weight normalization as above. Thus the product inequality is **automatically compatible** with any actual positive prefix counts and any polarity block sizes here, by the exact scalar valuation product formula and entropy. No unseen cancellation or special geometric existence theorem is needed for this numerical consequence on these tensors.

Two useful exact budget consequences are

    Σ_p Δ_p ≤ λ μ
            ≤ λ [log ||T||₂ − Ent(q_*)/2],
    μ ≤ log ||T||₁ − Ent(q_*).

The final inequalities follow from the log-sum variational formula with weights N_F² and N_F respectively (equivalently nonnegative relative entropy). They exhibit how total local arithmetic deficits consume actual witnessed-prefix multiplicity and key diversity. The archimedean upper comparison P_∞≤H+λ log||T||₂ follows directly from its variational form, so the first budget is also the ADL bound sharpened by the explicit positive entropy surplus. This is more informative than saying every rank-one scalar obeys a product formula; it uses the terminal single-valued output to organize a genuine multi-leg tensor, then accounts for its arithmetic and placement simultaneously.

For small positive λ, Δ_p/λ tends to E_{q_*}L_p (sandwich between expectation at q_* and maximizing q_λ; by compactness and strict unique H optimizer q_λ→q_*). Similarly (P_∞−H)/λ tends to μ+Ent(q_*)/2. Thus the per-unit-price limiting sum of finite savings is *exactly* the arithmetic multiplicity budget μ, while archimedean surplus contains the extra half-entropy term. These observations use no assumption of a special canonical source proof beyond R1427 polarity and finite actual incidence. Tensor powers T^{⊗m} at the same placed sites multiply counts for sequences, and all H/P_v values add exactly by the tensor-product axiom or the explicit formulas; q_* becomes q_*^{⊗m}. No coefficient array of growing size needs to be treated as one fixed-format estimate with a hidden new constant.

## G1433.4 — Genuine prime-power smaller-value approximants by actual prefix-count valuations

We also construct the local **congruence savings on tensor powers**, as in the requested Eto/ADL method rather than only evaluating local prices. For a fixed prime p set ν_F=v_p(N_F), μ_p=E_{q_*}ν_F. If μ_p>0, choose 0<ε<μ_p and let B_m=floor(m(μ_p−ε)). On T^{⊗m}, the nonzero key-sequence coefficient is N_{F₁}⋯N_{F_m}, with valuation Σ_j ν_{F_j}. Form Y_{p,m} by retaining only those key-sequence terms with Σν<B_m and setting all higher-valuation terms to zero. These are actual integral tensors of the same tensor-power format, with genuine congruences

    Y_{p,m} ≡ T^{⊗m} (mod p^{B_m})

entrywise: exactly deleted actual multiplicity coefficients are divisible by the indicated modulus; retained coefficients unchanged. There is no invented p-dependent value for individual witnesses. Different primes generally have different retained sets. No need to know a hidden mathematical SAT witness to define these tensors abstractly (but computing N_F remains counting work, not an FP routine). If all coefficients are deleted, Y=0 and the local saving is trivial/strong; use H(0)=−∞ or Eto's clause that the H bound is imposed only when Y nonzero.

For any length-m polarity sequence β, let k_β=∏_j k_{β_j} and k'_β be the number of retained key sequences in that block; define r_β=k'_β/k_β (zero if none). The same exact block formula for Y gives

    exp((H(Y_{p,m})−m H(T))/w) = E_{β∼π^{⊗m}} [r_β^α].

Under q_*^{⊗m}, conditional on β, all k_β key sequences equally likely, so E_β r_β is the lower-tail probability `Pr[Σν < B_m]`. Because α∈(0,1], concavity gives E r_β^α ≤ (E r_β)^α. For fixed base tensor, ν_F is bounded by V=max_Fν_F. If V>0, Hoeffding gives the rigorous bound `Pr[Σν<B_m] ≤ exp(−2m ε²/V²)` (if V=0 then μ=0 and we did not claim precision savings). Therefore, whenever Y_{p,m}≠0,

    H(Y_{p,m}) ≤ m H(T) − (2d ε²/V²)m.

This is a genuine prime-power precision linear in m with a geometric drop linear in m, uniform in the exponentially growing key alphabets. It uses only exact block decomposition and finite bounded-variable concentration, not an assumption that the different prime cuts can share one approximant. For any finite set of primes with positive μ_p, choose such epsilons and take the minimum positive drop for a common per-copy value s<H(T). All these Y_p,m satisfy the form of Eto's A₁ antecedent on the fixed placed tensor T. Their total achievable precision in this construction, in the limit m→∞ followed by ε_p→0, is

    lim (1/m)Σ_p B_{p,m} log p = Σ_{p selected} μ_p log p ≤ E_{q_*}log N = μ.

Selecting all primes of the finite prefix multiplicities gives equality in the last comparison. This is consistent with and stronger than the uniform global A₁ coefficient bound `≤log||T||₁` since μ≤log||T||₁−Ent(q_*). No dimension-dependent remainder was dropped; the estimates scale explicitly. If the base tensor itself varies with original input bound n, the concentration constant depends on its finite valuation range, e.g. V≤(log₂ total qualifying prefixes)/log₂ p. No guarantee of an efficiently constructed finite m or a small explicit representation of Y is made; the statement is per-copy asymptotic with a fixed base, exactly the relevant order of limits for arithmetic amplification.

Thus this source-specific relation really admits distinct local congruence savings and a uniform global comparison through tensor powers. It does **not** violate that comparison: the savings measure multiplicities of genuine prior records, and their sum is already paid for by ordinary integer size and key entropy. In contrast to Crofton's counterexample on general tensors, here true geometric direct-sum laws and the block-separable structure yield exact simultaneous accounting. A contrary inequality would need additional source-derived structural information not encoded by positive integer multiplicities alone.

## G1433.5 — Exact actual native fixture: arbitrary prime-power multiplicity with fixed keys and opposite actual terminal polarities

The budget μ measures genuine actual prefix multiplicity, but is not invariant under harmless source witness-choice expansion. We exhibit this on a single two-round true physical family, not just by multiplying arbitrary tensor entries. Fix distinct primes p_j and two lists of nonnegative exponents k_{0j},k_{1j}. For each branch b construct independent Boolean one-hot choice blocks of p_j variables, repeated k_{bj} times. Each block consists of the one positive clause requiring at least one true and the pairwise negative clauses requiring at most one true, hence exactly p_j possible genuine assignments. Use disjoint variable names and a selector bit s. Guard every branch-b one-hot clause so it is enforced only when s=b (prepend s if b=0, ¬s if b=1); every inactive branch variable is forced zero by the corresponding guarded negative unit. Include a tautological occurrence of s if both lists empty. This is an exact legal original marked CNF A with

    # {valid marked A assignments with s=b} = N_b = ∏_j p_j^{k_{bj}}.

For fixed primes the raw size is polynomial in the explicit unary exponents, including unary variable-name expansion, and first true assignment choices are genuine independent teacher witness data.

Use one fixed actual decision code with two live states: from true input origin move right to first input cell; on raw first bit 0 return terminal YES, on first bit 1 return terminal NO (malformed/empty physical input choose fixed NO); work heads/tapes unchanged. Actual literal degree u can be chosen sufficiently large and polynomial in explicit source data; actual elapsed always two transitions on nonempty words, so the old clock is respected even for very short raw input. The exact native transition conventions and serializer are those of C1201/native_wrapper1130.py (old scan symbol 1=raw bit0, 2=raw bit1; q=YES, q+1=NO). The formula A starts with raw open token 000, hence gets real YES. First source term queries A with invalid dummy; genuine successful canonical prefix includes exactly the actual separate marked A assignment, no other free history choice under canonicalization. Second source term reads s from that actual witness and:

- if s=0, submits a fixed legal contradictory unit pair B₀=(z)∧(¬z) with invalid challenge. B₀ starts with token0, hence real YES, but no valid independent satisfying assignment; actual final Q fails, polarity b=0.
- if s=1, submits the fixed legal empty CNF B₁ (raw one marker bit `[1]`) with the genuine valid marked empty assignment `[1]`. The code returns real NO, so actual final Q fails, polarity b=1.

The two keys B₀,B₁ and their actual terminal failure polarities are fixed as exponents vary. The machine is intentionally not globally absolutely safe (B₁ is a false NO), but is genuinely physically total, exactly allowed by R1427. This two-round source is canonically winning on this actual code/template, not universally winning on arbitrary machines. To place it in the hypothetical winning-W discussion, use a recognizable compiler family (public unary parameters in code data or a prescribed input-degree encoding, same real behavior) and this branch of the source on that family; on all other codes use original W, with harmless extra rounds as needed as in prior G1403/R1404 grafts. Extra padding can be chosen to preserve these actual qualifying prefix choices, or consider the explicit local two-round relation before grafting. We make no claim a minimum W contains this graft. It establishes that prefix multiplicity is not a canonical invariant of a terminal statement or even its polarity and genuine native verdict.

Our terminal tensor for the actual two-round fixture is exactly

    T = N_0 e_0⊗e_0⊗e_0 + N_1 e_1⊗e_1⊗e_1,

with k₀=k₁=1 and H=w log2, independent of the exponents. For example take N₀=2^a,N₁=3^b. The finite local values are

    P_2 = w log(1+2^{−λ a/w}),
    P_3 = w log(1+3^{−λ b/w}).

Both deficits are strictly positive when a,b>0. The actual q_* is uniform over the two keys, so local precision rates in §4 approach a/2 at 2 and b/2 at 3. The corresponding retained tensors select opposite lower tails of the genuine binary-key sequence multiplicities and may be disjoint. Their total precision budget approaches `(a log2+b log3)/2`, while `log||T||₁−Ent(q_*)=log(2^a+3^b)−log2` is at least this value by ordinary AM-GM. Exact local values, global bound, and per-copy tensor powers all vary with earlier actual witness multiplicity while keys and polarities remain fixed. This is not artificial coefficient scaling of a matrix; the counts arise from the exact canonical genuine prefix relation on actual raw Boolean formulas and physical runs.

## G1433.6 — Which additional source lemma would turn the arithmetic mechanism into a collapse?

The construction has three exact limitations for the main goal:

1. **Coverage.** K contains only actual reachable bounded terminal keys. Local valuations of positive counts do not distinguish a never-reached raw key from a genuinely negative raw key. The intrinsic single-valued bit b(F) on reached keys is already R1427's result, but it remains partial. No arithmetic identity here creates missing prefixes or forces arbitrary raw SAT/UNSAT queries into K. R1427.3's disjunction pullback cannot simply certify the formerly unknown other disjunct.
2. **Multiplicity vs existence.** Counting prefixes may be #P-scale; N_F, its prime valuations and the geometric tensor have not been computed uniformly in polynomial time from the compact actual proof parameters. Modular rank at a fixed prime sees a zero diagonal whether the key has no prefix or a nonzero count divisible by that prime. CRT with sufficiently many primes can separate zero from an integer bound only if those actual residues are computable; the exact terminal verifier is FP, but counting its accepted histories is not thereby tractable. Our fixture shows a prime can be made to divide every actual prefix count by genuine free witness choices, without changing SAT/polarity. Thus no fixed-prime nondivisibility or canonical low entropy follows from the source's intrinsic bit uniqueness alone.
3. **Global resource is already paid.** For this block-separable incidence/Gram tensor the full all-place inequality is a consequence of scalar valuation cancellation and entropy, even with genuine nontrivial separate-prime savings. Enforcing a larger claimed precision than μ while retaining a fixed per-copy H drop would require additional source transformations not supplied by the actual multiplicity construction. In particular no arithmetic law from the four active assumptions implies that certificate counts are near one or sufficiently uniform. Polynomial bounds on *length* of individual prefixes still allow exponentially many valid prefixes and μ linear in their bit length. Tensor powers remove sublinear errors but cannot remove this linear term.

A genuinely sufficient further step would be an explicit reduction mapping arbitrary raw target formulas into a public polynomially bounded terminal family, with checked witness-equivalent key transport and effective control of the certificate-existence/polarity relation (e.g. R1427.2 reachability itself gives NPSV/NP certifiers). Or one would need a different actual tensor whose forced local arithmetic deficits follow from a hypothetical W while its global coefficient size is bounded independently of hidden prefix multiplicity, so the product inequality would yield an actual incompatible bound. The present tensor demonstrates exactly how a natural source-specific incidence/Gram construction *fails* that latter requirement despite real local prime-power amplification. It does not rule out a different entangled tensor construction or a source-normalization argument; it identifies the missing bridge rather than inventing a new accepted arithmetic hypothesis. It is distinct from ROOT's SAT-sensitive weighted diagonal gap: here all coefficient weights are actual canonical prefix multiplicities, and the three-site local/global formulas use the intrinsic terminal polarity. No conventional independence or PH collapse claimed.

## Validation

`check.py` reuses actual C1201 native five-tape `Row, Machine, serialize, parse, scan_index`. Verified the two-live-state code with 1,944 exact serialized transition rows, actual two-step terminal verdicts at both fixed final raw keys, exact original marked raw parsing/assignment validation, seven conditional one-hot prefix fixtures, 5,698 candidate assignment controls and 55 genuine valid prefix counts with expected product multiplicities. Independently checked 30 finite local/global entropy budgets, 60 tensor-power additivity controls, 166 prime truncation/geometric drop controls and 5,105 actual integer deleted-entry congruences, including varying two-polarity block sizes. Floating comparisons only evaluate finite logarithmic/entropy numerical examples; the formulas, integer congruences, and asymptotic inequalities above are established analytically. No new full Lean formalization of local functions, source proof or native compiler; primary theorem scope made explicit. No commit/push.
