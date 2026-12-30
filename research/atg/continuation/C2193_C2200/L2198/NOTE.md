# L2198 — PH-noncollapse residual diagonal families and GLN modular proof-width obstruction

## 1. Main result

The reviewed GLN source supplies a useful robust rank obstruction for rational matrices congruent modulo one to a half-identity, and a separate exponent-box finite-group rank inflation theorem. We construct a genuine **exponentially large diagonal witness block inside residual canonical SAT instances**, even after any fixed polynomial-time solved-region excision of L2190 type. The credible premise is NP⊄P/poly, implied by PH noncollapse; no extra SAT-hardness exponent is needed. A hypothetical ordinary proof whose actual source supplies an all-block modular certificate factorization now faces an explicit cut-width / coefficient-support / height / error tradeoff. This is proof-sensitive and conditional on the stated source architecture: ordinary PV refutability itself is NOT proved to supply that architecture. Nor do we obtain conventional D nonproof merely from this actual high-rank block.

## 2. Actual canonical tagged witness block

Use L2158's conservative antichain normalizer κ_def with fixed local-totality cutoff k₀ (default 2), not an arbitrary opaque canonicalization. For arbitrary legal raw G0 of length n take G=κ_def(G0). On a positive G0, G is marked canonical and satisfiable, with q densely named variables and a genuine witness α. (For an unsatisfiable G0, simply normalize the assembled tag output again if necessary; that preserves SAT and cannot introduce false positives in the later cover argument.)

Choose m≥1 fresh tag coordinates a_1,…,a_m after all G variables, plus shared highest guard v. For each s∈{0,1}^m append

    (a_i=s_i ∨ v=0) ∧ (a_i=s_i ∨ v=1),  i=1,…,m,
    (a_1=1−s_1 ∨ v=0).

Sort clauses and literals according to actual raw encoder; call marked word F_{G,s}. First two clauses force a_i=s_i, independently of v. Last forces v=0. All true core witnesses extend; restriction gives a genuine G witness. Clauses disjoint in names from G; since G satisfiable has no empty clause, no cross subsumption. Tag clauses are distinct non-taut binary clauses, variables already dense. Highest v has both polarities and is not total in v with some earlier assignment (a_i≠s_i); or its local earlier support m>k₀ already stops deletion. Thus κ_def stops at actual greatest variable; the whole marked formula is fixed. This is not the old pure-unit tag family that κ_def erases. All tags for fixed G,m have same raw length, polynomial in n+m despite unary names, and distinct literal marked encodings. F construction is actual FP and raw grammar witness transport uses only supplied material.

For fixed α valid on G, define actual marked witness w_t=(α,t,0). Literal original G2012/G2004 Val on historical C1201 raw grammar satisfies

    Val(F_{G,s},w_t) = 1 iff s=t.

This is an identity pattern of actual raw witness relation, not a matrix of answer signs merely equivalent in truth. Controls use exact historical L2158 κ_def and historical Q.val. Note F_{G,s} need not have a unique whole witness when G has more witnesses; the selected α slice is sufficient. There is no assumption α is computed by FP or supplied to a solver. The diagonal block is a standard external mathematical witness family used for the lower bound.

## 3. Why the entire identity block cannot be excised by easy regions

Let B(e,F) be ANY fixed FP-recognizable solved region with a fixed FP exact SAT sign algorithm on B∩Can (for L2190, a positive witness algorithm is also supplied, but sign alone suffices here). Allow a sequence of parameters e_n with polynomial bit length in n chosen nonuniformly; all claims below apply to every such sequence. Set m=n (large n). For general marked raw input G0, form G=κ_def(G0), then κ_def(F_{G,s}) on legal input, and immediately reject malformed marked input by actual parser. The final extra normalization does nothing for positive G0 but on negatives ensures Can so B solver's promise applies. SAT polarity preserved throughout.

Fix any inverse polynomial δ(n)>0. Suppose at every sufficiently large n, for EVERY satisfiable G0 of raw length n at least δ(n) of its 2^m tagged canonical formulas belong to B(e_n,·). Choose t=ceil((n+2)/δ(n)) independent uniform tags (with replacement). A particular positive G0 is missed with probability ≤(1−δ)^t≤exp(−δt). There are at most 2^n raw words. Union bound <1; hence a fixed list of t tags hits B on EVERY positive G0 of that length. This list and e_n have polynomial advice length. On input G0, compute its tagged formula for each advice tag, test B, invoke the honest solved-region decider when in B, accept iff any returns YES. For positive input some tag hits surely; for negative input no true SAT tag, no false YES. Thus original marked raw SAT in P/poly, and Cook reductions into this polynomially related unary-name raw encoding imply NP⊆P/poly. Finite small lengths hardwire. This contradicts NP⊄P/poly, derived from PH noncollapse by Karp–Lipton [1].

Therefore for **each fixed B, polynomial advice sequence e_n and inverse polynomial δ**, infinitely many n have some genuinely SAT raw G0 such that less than δ fraction of its tagged family is in B. With δ=1/2, obtain a residual tag subset S with N=|S|>2^{m−1}. This selects a SAT core, not merely an arbitrary hard-to-decide UNSAT input, so a fixed actual α exists and the residual witness matrix remains diagonal. Can simultaneously excise finitely many FP solved regions by their FP union, with actual decider on selected region. The construction also evades L2190 logarithmic short-cutoff directly when |e_n| polynomial, since these marked raws grow at least linearly in m. The stronger statement matters for future tractable-region excisions, not just length.

This is an infinitely-often external theorem, not eventual hardness or an effective uniform process to find G0. NP≠coNP alone is NOT asserted to imply NP⊄P/poly; PH noncollapse does. P≠NP alone would not contradict the polynomial advice algorithm. No assumptions about arbitrary source visiting this block. No public model or proof independence follows merely from this SAT incidence structure.

## 4. New modular rank/width obstruction for an actual proof-derived certificate

Pinned GLN commit 9924a353b78b2920c20fdf585ae0e302d6206451, Lean 4.34.1; external source read-only, not imported or built in repo's 4.26.0. Relevant exact source theorems:
- ExpansionStep.rank_of_odd, and ExpansionStep.RankBounds.card_le_rank_mul [2,3]: for rational N×N A, |A_st|≤2^h (h≥0 integer) and every entry differs from δ_st/2 by an integer plus error ≤1/(16N), conclude N≤rank(A)·(h+floor(log₂ N)+8).
- rank_keptValueOn_le [3]: a width-R product-sum factorization over exponent vectors with final support in dimension i / bounded total length d gives extracted scalar rank ≤R(2d+1)^i. Slightly more generally a coordinate box [-d,d]^i suffices by the same reduction argument.

For clarity the first bound is not ordinary rank of Val, nor rank of an integer-rounded correction: A itself may be low-rank despite near half-identity modulo one. Write E for small errors and Z integer shifts so 2(A+E)=I+2Z. That integer determinant is odd, giving |det(A+E)|≥2^{-N}. Multilinear row expansion of det(A+E) has only subsets of at most r=rank(A) A-rows contributing (more rows would be linearly dependent). Leibniz bound gives |det|≤2^N·N!·ε^N·(2^h/ε)^r; with ε=1/(16N), N!≤N^N yields 4^N≤(2^h·16N)^r. The quoted weaker bound follows. This is the mathematical mechanism independently inspected; no claim of a new Lean port.

Now fix a hypothetical actual ordinary PV proof W, with chronological source terms and actual canonical/raw and response transports as L2174/L2190. Suppose a proposed proof analysis really associates to W a rational matrix certificate on the residual F_{G,s},w_t block of §3, not only on one actual path, with the following independently checked interfaces:

1. Actual all-block **phase soundness/coverage**: each diagonal certified modular half, each offdiagonal modular zero, each within ε≤1/(16N), relative to actual marked Val demonstrated above. This needs actual proof-source local link on all crossed pairs; the existence of W or a trace log does not assert it.
2. Actual separated decomposition A=Σ_j Σ_{l≤R_j} f_{jl}(s)g_{jl}(t), with fixed rational factors, justified by its proof-source cut or relation compiler. Integer correction/error terms cannot be silently discarded or counted as rank-zero unless justified.
3. Actual |A_st|≤2^h uniformly. Only magnitude, not denominator, enters GLN. Any algorithm to produce coefficients must separately pay for bit representation; unrelated arbitrary real factors are not actual proof data.

Then rank(A)≤Σ_j R_j, so

    Σ_j R_j ≥ N/(h+floor(log₂ N)+8).

In particular N>2^{m−1}, h=poly(n) implies exponential total width (in tag count m=n). If each of r branches supplies a rational tensor cut with at most b Boolean crossing wires and all mixed dependence factored through those configurations, R_j≤2^b; at least b+log₂r+log₂(h+m+8)>m−1. This is a genuine obstruction to that proposed uniformly small proof-derived factorization. Actual proof source may compute direct equality across many independent tag coordinates with no small cut; no inference arbitrary proof gives low width.

### Exponent-vector refinement (actual GLN arithmetic method)

The more fruitful GLN mechanism allows factors over integral Laurent polynomials in i shared exponent coordinates. Suppose actually T_st=Σ_{l≤R} P_ls Q_lt in Z[Z^i], with only FINAL T_st coefficient support in [-d,d]^i, and a fixed additive functional φ (e.g. selected coefficient weights) giving A_st=φ(T_st). Individual factor supports may be far outside that box. Set M=2d+1 and map exponents mod M in each coordinate into finite group (Z/M)^i. This is a ring homomorphism, injective on the FINAL support (centered residue representatives). Define linear ψ on the finite group algebra assigning to each residue its unique centered exponent weight. Then ψ(red(T_st))=φ(T_st) exactly. Expand convolution:

    A_st = Σ_l Σ_{g∈(Z/M)^i} red(P_ls)[g] · ψ(g · red(Q_lt)).

Thus rational scalar rank≤R M^i. This is the actual finite-group argument of GLN rank_keptValueOn_le; final support, not factor supports, is sufficient. For different branches use sum of individual inflated widths and require final support/functional conditions per branch. Apply modular theorem to get

    N ≤ R(2d+1)^i (h+floor(log₂ N)+8).

For R≤2^b and N>2^{m−1},

    b + i log₂(2d+1) + log₂(h+m+8) > m−1.

A proof exhibiting few crossing bits, few retained exponent coordinates, modest d/h now cannot meet the certified all-block phase target. This uses GLN's nontrivial arithmetic exponent-extraction ingredient rather than ordinary exact rank alone. A different algebraic source compiler could supply these factor hypotheses; presently ordinary arbitrary PV refutations do not.

### Partial coverage: quantitative cross-pair confusion

If all diagonals are correct, but only some crossed pairs certified, put an unordered edge {s,t} whenever either offdiagonal entry fails the prescribed modular accuracy. Let E be edge count and α_graph independence number. Each independent set I of cardinal S gives a clean principal submatrix; its error ≤1/(16N)≤1/(16S), rank≤r, height≤2^h. Thus α_graph≤rL with L=h+floor(log₂N)+8. Randomly order vertices and keep every vertex earlier than all its neighbors: kept set independent and each vertex kept with probability 1/(deg+1). Jensen/Cauchy gives α_graph≥Σ1/(deg+1)≥N²/(2E+N). Hence

    N² ≤ r L (2E+N),     E ≥ N²/(2rL)−N/2.

This forces many bad crossed pairs if the proposed width is too small, even with partial soundness. If diagonal coverage incomplete restrict to the actual diagonally certified subset first. No arbitrary forecast theorem; this is an explicit diagnostic for proof-specific branch/compiler certificates claiming all-block or low-confusion coverage. Width bound may be replaced by exponent-inflated width justified above. The rank/error mechanism cannot repair genuine false-positive/cross-pair failures without an independent source rule.

## 5. Significance and remaining problem

Prior work L2182 showed hard exact next-key forecasts even from winning-source detours; L2190 eliminates fixed tractable palettes by actual wrappers. The residual theorem above supplies a large canonical witness block that survives ANY fixed FP solved-region normalization under credible PH noncollapse, so GLN rank pressure does not vanish merely by easy-instance excision. But the current independent bottleneck is **source coverage**: a hypothetical finite KPT learner may never query those F_{G,s}; even if it does, its proof can depend arbitrarily on complete supplied histories, and no theorem presently maps its proof clauses to an all-crossed witness matrix with verified modular phase/cut, support and height bounds. Neither the physical compiler nor proof syntax alone gives this.

Consequently a successful next loop should target an actual proof-normalization theorem yielding a certificate of the three interfaces, or exploit a guaranteed clean subset / bound on cross-confusion for actual proof trace. This cycle does not prove unconditional/conditional conventional P vs NP independence, nor novelty of GLN itself. It provides a noncircular hard residual witness target and an exact obstacle for a specified arithmetic proof-source architecture.

## 6. Verification

Eight Lean checks: exact Boolean tag pair, actual abstract tag guard, core-witness relation, finite advice-cover correctness logic, centered residue injectivity, and three arithmetic budget implications. Five axiom-free, others standard propext/Quot.sound, no sorryAx. GLN theorem and covering/graph probabilistic arguments external; not imported as new axioms or claimed directly formalized. Exact Python controls use historical marked raw parser, κ_def, and actual Q.Val: 12 canonical tagged families, 5,376 half-identity entries plus 5,376 wrong-guard negatives, raw max751 bits. Numerical exact rank controls: five modular half-identity matrices (N=2,…,32) rank N/2 using 2×2 rank-one blocks with large integer shifts and error ≤1/(16N), illustrating exact rank may drop; 21 cross-confusion block matrices. Exact Laurent finite-group extraction 980 matrix entries in dimensions1/2 with individual exponents outside final box, no floating error. Finite controls are not arbitrary proof compiler coverage or empirical evidence for PH noncollapse. No commit/push.

[1] R. Karp and R. Lipton, Some Connections between Nonuniform and Uniform Complexity Classes (STOC 1980), https://doi.org/10.1145/800141.804678 (Karp–Lipton collapse).
[2] GLN pinned ExpansionStep.lean: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/DiagonalArgument/ExpansionStep.lean
[3] GLN pinned underlying RankBounds.lean: https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/DiagonalArgument/ExpansionStep/RankBounds.lean
