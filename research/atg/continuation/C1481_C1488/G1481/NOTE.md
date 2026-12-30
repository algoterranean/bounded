# G1481 — Actual source involutions with a noncircular signed normalization

We construct a family of real native finite Skolem diagrams for which the ROOT1479 first-failure ATA criterion holds uniformly over arbitrary source edge predicates, **without identifying a successful candidate or evaluating every final Q**. The signed weights come from a bipartition kernel of the actual admissible involution incidence, not from placing exceptional mass on a known good branch. This is a meaningful but restricted positive class; a simple matching obstruction also proves its existence, and no coverage of arbitrary ordinary E diagrams follows.

## 1. Actual source family and first-failure involutions

Let G be a finite forest on r≥3 vertices, with a proper edge coloring by j=1,...,s, s≥2 (each color's edges are pairwise disjoint). Suppose one connected component C has bipartition A,B with |A|−|B|=Δ>0, after orienting the parts as needed. The particularly transparent family is an odd path on 2k+1 vertices, alternating two edge colors, with Δ=1. The forest, colors and vertex ordering are public source structure, not derived by solving final SAT.

Fix one literal actual native standard code Hyes from E1470 (constant genuine first-terminal YES, one live state, unary degree2). The first actual raw key F_r encodes an index v∈{0,...,r−1}: use n=ceil(log₂ r) bits and conjunct the exclusion clauses for each bit word ≥r, with tautologies on each bit when needed. Each exclusion clause is false exactly on its excluded bit word, so there are exactly r canonical marked assignments, one per vertex, no auxiliary multiplicity. Raw unary naming remains polynomial in r; alternatively use a comparator Tseitin encoding with uniquely forced gates. This first call has genuine physical YES and one of these actual separate witnesses. Its actual prior physical history and clock are independent of v (the raw key and code are fixed). Let D denote all other shared public data, including that genuine record, the code, and any shared parameters. The source may use arbitrary fixed FP Boolean predicates A_j(e,D) for edges e of color j; they need not be solved or evaluated across all candidates to define the weight construction.

The actual later call at stage j selects either Fno (the literal legal empty-clause formula of E1470) or Ftaut (the actual legal one-variable tautology) depending on previous coverage:

* In color order j, select an edge e of color j iff A_j(e,D)=1 and neither endpoint has been covered by an earlier selected edge. The color class is a matching, so this is well-defined without any same-color conflicts. This greedy selection is a fixed FP procedure in the explicit graph and data; for a fixed finite diagram its term can compute its own incidence flag from v and the shared D. It does not need to enumerate all final native Q results.
* The j-th later call queries Fno iff v lies on a selected edge of color j, else queries Ftaut. These choices can be computed from the actual first returned witness word, not a separately guessed vertex. Each later submitted challenge pair uses a distinct fixed raw challenge tag (e.g. j+1 zero bits); the first call uses the empty challenge. Supply the genuine actual constant-YES physical record at each later key, and the fixed marked tautology witness as its proposed separate assignment. If Fno is chosen, no separate verifying assignment exists. If Ftaut is chosen, the supplied genuine witness verifies. Thus the stage's actual Q fails exactly on vertices of the color-j selected edges.

All later source calls may be flattened and evaluated even on rejected branches, as in E1478's source export; the canonical valid execution stops only when testing the first failure. Because selected edges across all colors are disjoint, the first-failure subsets B_j are exactly disjoint unions of complete eligible color-j pairs, each paired by the actual edge-endpoint involution. Earlier passed checks are preserved under that involution. This is stronger than invariance of a later isolated predicate; it ensures the actual *first* failure partition used by ATA. Source predicates may depend on the full common earlier physical data and edge index, but not on the choice of endpoint separately, unless endpoint invariance is proved. Different complete (F,w) challenges have distinct fixed tags, and identical ones use identical actual replies; hence a candidate outside all B_j gives a coherent joint standard Skolem realization. Ordinary E old axioms and all mixing hold in the resulting standard expansion, since shared Boolean selectors choose an ordinary 0/1 case, and the finite Q instances genuinely pass. A total standard s extends the finite complete-pair replies arbitrarily. No weaker formula-only assignment caching is used.

This source family is nontrivial for existence in the sense that the A_j are arbitrary edge functions, and no fixed successful vertex need exist uniformly across flags. On an odd path, distinct maximal selected matchings can leave any odd-position vertex unmatched, including different endpoints. The theorem and weight rule below apply to all choices without locating the unmatched vertex, even if the predicates on edges are computationally expensive FP terms. There is, however, a simpler independent combinatorial proof: selected edges form a matching, which cannot cover an odd path or an imbalanced bipartite component. We are testing the actual ATA technique on a general unknown-source-outcome family, not claiming a new no-matching theorem.

## 2. Source-derived signed normalization by an actual involution kernel

Use one common two-site placement at distance1 and Mat_{2s}(Z). Let P_j be the rank-2 diagonal projector onto two independent labels allocated to color j; these P_j have disjoint support. Fix a small integer t≥1 and distinct primes p_j (e.g. first s primes). Define the desired positive small anchor

    X = Δ Σ_{j=1}^s p_j^t P_j,

so H(X)=log(2s), ||X||₁=2ΔΣ p_j^t. Choose integer m later. The desired aggregate on an eligible color-j edge within C is

    R_j = Δ p_j^m P_j.

Build provisional integer vertex labels B_v in the chosen tree component by rooting it, assigning B_root=0, and recursively along each edge e=(u,v) of color j set

    B_v = R_j − B_u.

Because the component is a tree, the values are unambiguous; every edge satisfies B_u+B_v=R_j. Every provisional coefficient is a multiple of Δ. Set labels zero on all vertices outside C. Let Btot=Σ_v B_v. On C let σ_v=+1 on A and −1 on B. Every actual eligible edge pairs opposite σ, and Σ_{v∈C}σ_v=Δ. The adjustment

    K=(X−Btot)/Δ    (an integral matrix),
    W_v=B_v + σ_v K for v∈C; W_v=0 otherwise

is therefore one common signed source label rule. The term σ_v K is an explicit cancellation along every endpoint involution: W_u+W_v=B_u+B_v=R_j. Yet its total over the complete first-stage cube is ΔK, yielding the exact known anchor Σ_v W_v=X. This is a first-stage source involution kernel/boundary imbalance formula, **not** an adjustment at a located successful candidate. It is independent of all A_j(D), of which edges are selected, and of actual later Q outcomes. It uses only r, explicit eligible adjacency, colors, Δ, t,m and fixed projectors.

For the alternating odd path this can be written without graph traversal: B_0=0, B_{i+1}=R_{color(i,i+1)}−B_i, σ_i=(-1)^i, Δ=1. Take K=X−Σ B_i. All pair sums cancel the adjustment. This is an actual signed normalization covering arbitrarily many unknown candidates, unlike the earlier four-choice weight table in which a particular good pattern was already visible. The weight magnitudes may be large but integer bit lengths polynomial in the explicit graph and m log p_s; the anchor remains small. No enumeration of actual failed Q rows is used to construct W.

## 3. Genuine ATA type-discard budget for all predicate selections

Let n_j be the unknown number of selected color-j edges inside C. Actual failure-block sums in the common placement satisfy, independently of knowing n_j,

    T_j = Σ_{v∈B_j} W_v = n_j R_j = n_j Δ p_j^m P_j.

Edges outside C have zero weight. Each nonzero T_j has rank2 and is divisible entrywise by p_j^m. All actual graph overlap has been resolved by the greedy first-failure definition, so every vertex belongs to at most one failure block. If no genuine joint success exists, then the first-stage Ω is covered by these blocks, so X=Σ_j T_j. The latter implication does not assume which vertex outside B_j exists. Indeed if no success **inside C**, the same identity holds, because all outside labels vanish.

Use power N of the true anchor X. Under that all-failure identity, expand into ordered products of actual T_j; their rank at two sites is at most2^N. At prime p_i discard every product with number of i-type copies ≥ceil(N/(2s)); each dropped term is divisible by p_i^{m ceil(N/(2s))}. Retained integral Y_{i,N} is congruent to X^⊗N at that precision. If some T_j=0 it only lowers rank. For each i the retained term count is bounded by exp(N h_i^*+o(N)), where h_i^* is the maximum of Shannon entropy on types q with q_i≤1/(2s). The unique unconstrained maximum log s is uniform (q_i=1/s), excluded by the strict constraint; thus h_i^*<log s. More explicitly for s≥2,

    h_i^* = h(1/(2s)) + (1−1/(2s)) log(s−1) < log s,

with h binary entropy (entropy maximized by distributing the remaining mass equally). Therefore

    limsup F(Y_{i,N})/N ≤ log2+h_i^* < log(2s)=F(X).

This is dimension-uniform; actual ranks use Mat dimensions (2s)^N and full type multiplicities, not a false symmetrization or powered-difference argument. The simultaneous normalized local precision is at least

    (m/(2s)) Σ_{i=1}^s log p_i.

Choose m large enough that this strictly exceeds log(2ΔΣ p_j^t)=log||X||₁. This choice depends only on source graph parameters, not unknown selected edges or successful witness. Thus the genuine simultaneous A1 inequality (valid for this two-site rank functional by the ordinary determinant argument) contradicts the all-failure identity. There is an actual first-stage vertex in C outside all first-failure sets, with full coherent native Q replies. The signed total normalization, local prime-power savings at different places, and global per-copy contradiction are explicitly noncircular with respect to the unknown source outcomes. On the two-color path choose t=2, Δ=1, m=20, threshold N/4 at primes2,3, exactly the ROOT1479 numeric slack 5log6>log26; the result is independent of path length and flags.

This proof establishes the actual ATA first-failure template on a transparent infinite family of finite diagrams with arbitrary edge flags, not merely one previously solved four-choice source. It does not use arbitrary assignment to a missing branch. Nevertheless, these same diagrams have a much easier matching-count proof from Δ≠0. The arithmetic argument is a proof-pattern calibration and shows a concrete way of obtaining the signed structural hypotheses without enumerating successful witnesses; it is not an independence step for unrestricted source terms.

## 4. Sharp incidence obstruction and next target

The normalization equation on a general graph with prescribed edge sums R_e is solvable only when alternating sums on even cycles vanish; on a bipartite tree it always works. The homogeneous equation W_u+W_v=0 has one free checkerboard scalar/tensor per connected bipartite component; its total is the bipartition imbalance times that scalar. On a balanced component the kernel contributes zero total, so this mechanism cannot adjust the anchor. Even more strongly, if the structurally eligible edge graph has a perfect matching, every label assignment satisfying W_u+W_v=R_color(e) forces total anchor to be the sum of those matching edge aggregates. It is then impossible to choose simultaneously the small X above and the corresponding prime-power low-geometry aggregate bounds producing strict A1 excess. This is a mathematical obstruction, not a claim that the actual final flags select that matching. The signed normalization detects a genuine **structural exact cover deficiency** in the allowable involutions; it does not derive such deficiency for arbitrary ordinary E or native proof source diagrams.

The next nontrivial target is a source where actual first-failure sets admit independently proved orbit/coboundary constraints with a normalization defect **not already furnished by an elementary known obstruction to covering** (or where the proof structure itself forces the relevant imbalance in an arbitrary unresolved diagram). General E source terms may inspect every witness bit, native code and full histories, and arbitrary failed Q predicates need not preserve any eligible involution. No theorem deriving these symmetries from ordinary proof syntax has been found. This result therefore does not prove all finite diagram feasibility, conventional PV consistency, or a new class-separation implication.

Finite controls verify edge-pair sums, source-independent signed anchor, unknown selected matching blocks, true count/valuation/type budgets, and actual constant-YES raw native reply controls. The Lean finite fixture below extends E1470 using its original packed/clock/Q checker at a small path, enumerated only for testing; the general proof does not enumerate flag outcomes or select a witness. No push/commit.

Actual Lean control results: using the original E1470 packed physical and clock checker, five representative (A-mask,B-mask,vertex) paths gave (3,3,4) true, (3,3,0) false, (0,3,0) true, (0,3,4) false, and (1,2,2) true, in exact agreement with the selected-edge flags. A separate cheap pure source branch computation checks all 16 pairs of flag masks on the five-vertex path and finds at least one vertex outside the failure blocks in each. These are executable evaluations, not kernel theorems of the full graph source. The actual query terms here read the first genuine returned assignment to decode the vertex, then compute the two later raw formulas; the finite E1470 verifier receives these evaluated literal terms. No general compiler from arbitrary graph FP terms into the tiny executable Expr fragment is asserted.
