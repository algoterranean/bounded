# L1434 — Exact arithmetic amplification for actual native-Q fibres, and its failure to distinguish proof strength

**Objective.** Apply the genuine arithmetic tensor geometry (ATG/ADL/SIM) local-global comparison to a concrete verified old-Q witness/trace correlation tensor rather than a generic rank surrogate. This produces an exact arithmetic deficit and per-copy precision bound, and a sharp obstruction: the fixed-key actual Q checker has integral rank-one fibres, and direct-sum padding or counting multiplies scalar heights by precisely the amount needed to pay for its local savings. No NP≠coNP/PH-noncollapse consequence follows from that representation alone. Any successful attack must retain genuine cross-key/source coupling, not just individual verified fibres or their multiplicities. The arguments use the existing native deterministic record/Q semantics, not a new native compiler. The adelic functionals' existence is imported from the cited primary theorems, not formalized afresh in Lean.

## L1434.1 Exact factorization of the actual old Q checker

Fix standard legal actual public tuple p=(e,u), raw active legal marked CNF F, and finite explicitly bounded sets A of submitted challenge words w and Z of complete proposed reply words z. They can be the entire words up to explicit native clock/encoding bounds, or any finite subsets. Make the 0/1 integer matrix

    C_{p,F}(w,z) = [Q(p,F,w,z)].

This is a genuinely verified old-Q correlation, not a SAT oracle or an arbitrary Boolean relation. In the original old Q of ROOT1264, physical first-terminal trace validity is independent of submitted assignment w; the YES separate certificate field is part of z; the NO field checks ¬Val(F,w). Determinism and genuine first-terminal clock imply that all physically valid records for the exact key have the same terminal sign (or none). Therefore exactly one of the possibilities holds:

* actual YES: C(w,z)=1·[PhysYES(p,F,z) and its independent YES field validates F];
* actual NO: C(w,z)= [¬Val(F,w)]·[PhysNO(p,F,z) and NO reply format is legal];
* no actual genuine first-terminal record in bounds, or no successful complete reply in A×Z: C=0.

Here Phys includes the actual physical parser/history and required legal record field checks; no canonical signed assignment is recovered from the tape. Thus any nonzero fibre is exactly u⊗v with 0/1 nonzero vectors u,v. This includes actual negative keys with genuine NO, actual positive keys with genuine NO and only invalid challenge (delayed upgrade vulnerability), and actual positive keys with genuine YES. A genuinely negative YES yields zero. We use the original old Q, not the stronger designated-output Q_out. Inactive and malformed guards can be treated separately as fixed pass/fail fibres; no need to include them.

This factorization uses *actual standard* traces and deterministic semantics. A formal PV proof of the factorization would need its actual native/checker identity, as in R1412. No complexity consequence is asserted merely from the semantic identity. The rank of a nonzero fibre is one over every field, regardless of the hardness of finding its nonzero rows or columns. Indeed an integral linear map sending scalar 1 to u (respectively v) and the coordinate projection to a 1-entry are both operator norm≤1 at every finite place. They witness mutual integral restrictions between C and the scalar 1; no computationally efficient way to choose a 1-entry is assumed. This is a statement about geometric value and local comparisons, not a procedure for finding witnesses.

## L1434.2 A direct native correlation tensor and exact trivial local savings

Choose k distinct public raw keys/tuples (p_j,F_j) with nonzero fibres under the chosen finite bounds. For fixed finite placements S of m≥2 sites, assign each site an independent orthogonal **tagged block** j, and place the corresponding two fibre factors u_j,v_j at two of those sites; all other site factors for block j are trivial one-dimensional vectors. Construct the genuinely correlated block tensor

    T = ⊕_{j=1}^k (u_j ⊗ v_j ⊗ 1 ⊗ ... ⊗ 1).

As above, the obvious blockwise maps send shared index D_S(k)=Σ_j e_j⊗...⊗e_j to T and back, by integral point maps of local norm≤1 at every finite place. Projection at each block chooses a known nonzero coordinate existentially. These maps preserve block tags and can be made simultaneously for every prime (all entries integers 0/1). Thus for every geometric H and admissible P_v of ADL A.1 / SIM 1.3 / ERH 4.2,

    H(T)=H(D_S(k))=W(S) log k,
    P_v(T)=P_v(D_S(k))=W(S) log k    (finite v).

The direct-sum rule applied to k scalar blocks gives these identities (or the normalizations on shared indices). At each finite place there is no gap H−P_v. For ERH's B_v supremum, every admissible P_v has this value, so H−B_v=0 as well. By additivity on tensor products, for every N, H(T^⊗N)−P_v(T^⊗N)=0, with no uniformity loss, regardless of actual native trace lengths, source degree or prime. This is the strongest possible exact obstruction to getting prime savings from this natural representation. We do not merely estimate a rank; we determine the actual adelic values on these concrete verified fibres in arbitrary fixed placements, directly by the integral maps.

There is a crucial scope limitation: tagging every site independently by j discards cross-key overlaps. A single public-key index with shared candidate/record alphabets (without duplicate independent tags), or a tensor jointly indexed by an actual KPT prefix in which the next raw key is computed from previous z, need not be integrally equivalent to a shared index. Precisely those cross-key incidences might give nontrivial arithmetic information. The present theorem cannot be used to exclude them. Nor does it determine which fibres are nonzero; that remains a potentially difficult existential relation.

## L1434.3 Weighted or counted native fibres: explicit prime-precision/height theorem

Consider a proposed attempt to restore arithmetic structure by giving each of the above nonzero verified fibres an integer weight m_j≠0 (e.g. actual number of represented accepting witness fields or native certificates). Form T_m=⊕_j m_j(u_j⊗v_j⊗...⊗1). The same exact integral maps give mutual finite-place restriction equivalence to the small weighted shared-index tensor

    D(m)=Σ_j m_j e_j⊗...⊗e_j.

Set W=W(S)>0 and λ>0. The ADL A.1/SIM 1.3 rules now give the explicit values

    H(T_m) = H(D(m)) = W log k,
    P_{p,λ}(T_m) = P_{p,λ}(D(m))
                  = W log(Σ_j p^{−λ v_p(m_j)/W}),

for rational integer weights at any place above p normalized |p|_v=p⁻¹. The global functional is scalar-invariant; the local functional on a scalar multiplies λ log|·|_v and combines disjoint blocks by soft-max W. Values are independent of the admissible realization, even for simultaneous choice of laws or per-tensor supremum; fixed-average case gives the identical formula at its scales on common planar apartment. Let δ_p=H−P:

    δ_p = − W log((1/k)Σ_j p^{−λ v_p(m_j)/W}).

For every p, if at least f_p k of the weights are divisible by p^{q_p} (0≤f_p≤1, integer q_p≥0) then

    δ_p ≥ −W log(1−f_p+f_p·p^{−λ q_p/W}).                 (1)

This is a genuine local precision saving: count the fraction with valuation≥q and upper-bound other summands by one. Apply the actual simultaneous adelic inequality to the integral D(m), not to the potentially larger native tensor: the finite deficits agree by exact maps, while D(m)'s Frobenius norm is sqrt(Σ_j m_j²). Thus for any finite prime set P,

    Σ_{p∈P} −W log(1−f_p+f_p·p^{−λ q_p/W})
        ≤ Σ_p δ_p ≤ λ log ||D(m)||₂.                     (2)

This exact bound has size independent of actual witness/trace alphabets. In the N-fold tensor power, grouped at same placements, D(m)^⊗N is a weighted shared-index tensor with k^N blocks and weight products m_{j₁}...m_{j_N}. By local and global additivity its deficit is exactly Nδ_p; ||D(m)^⊗N||₂=||D(m)||₂^N. Even as alphabets grow exponentially, division by N gives (2) with zero error. This is a true per-copy example of the source ATG mechanism (ADL/SIM local-global inequality plus additive geometry), not a generic assertion that rank survives tensor powers.

### Stronger scalar barrier

Despite exact positive δ_p for some choices, Jensen's inequality (convex exponential) gives

    δ_p ≤ (λ/k) Σ_j v_p(m_j) log p.

Sum over all primes using ordinary integer factorization:

    Σ_p δ_p ≤ (λ/k) Σ_j log |m_j| ≤ λ log max_j |m_j|.    (3)

This is stronger than (2)'s global upper bound; the proposed new correlation inequality in this restricted family is already implied by ordinary scalar product formula and direct-sum rule. No tensor arithmetic improvement is possible here independently of nontrivial cross-block interactions. For example if every weight is the same M, δ_p=λ v_p(M) log p and Σ_pδ_p=λ log|M| exactly. A common factor M merely raises the coefficient height by log|M|, matching all savings. Counting a larger number of teacher certificates is therefore not automatically a geometric obstruction to a winner.

## L1434.4 Why actual witness-count padding can manufacture arbitrary precision without new proof information

The weighted model can be realized by genuine native witness multiplicity, rather than invented weights. Choose an actually physical-total always-YES candidate e and let F be any fixed satisfiable legal marked raw CNF. Let F[M] be a polynomial-size legal raw extension with extra t=ceil(log₂(M+1)) free bits representing integer b subject to 0≤b<M; encode comparator by deterministic Boolean gates and exact Tseitin constraints, with gate values uniquely determined by b. The original marked assignment can be projected from any valid F[M] assignment, and each original valid assignment lifts in exactly M ways (canonical assignment representation; unused raw variables accounted for explicitly). Choose actual polynomial literal clock sufficient for fixed simple e and raw sizes. The physical verdict remains YES on every tagged F[M], and the separate genuine YES field is precisely these assignments. Thus its accepting-witness multiplicity is M times the old count while its SAT truth is unchanged and there are exact FP witness projections/lifts for every positive integer M supplied in binary. The same holds for a fixed prefix verifier relation augmented by independent bounded dummy bits; if using actual old W the source must preserve this padding, and we do not presume arbitrary W does. For one-key always-YES family the witness multiplicity scaling is exact and independent of source proof complexity.

If a proposed arithmetic encoding contracts the accepted teacher-witness axis by an all-ones linear map, weights become counts. At finite places this contraction is integral norm≤1, but its archimedean norm is generally √(axis size), so the coefficient-height budget changes. In the above case local valuations gain v_p(M) log p for every p dividing M, while the compressed scalar coefficient grows by M. Equations (2)–(3) account for this exactly; after tensor powers gains and costs grow equally linearly in N. One cannot claim this artificial prime precision certifies a new negative proof or PH collapse. This is a concrete representational countercalibration in the real separate-witness native protocol. It does not rule out a genuine encoding whose multiplicity is invariant under harmless padding and whose inter-fibre congruences stem from source logic rather than arbitrary counting.

## L1434.5 What an actual source-sensitive next tensor must preserve

For fixed winning W, the disjoint product of exact terminal prefix-check P_W(p,F,h) and Val(F,a) is identically zero in the genuine standard structure (R1412), so directly applying a nonzero-tensor product inequality to that product is invalid. The blockwise verified fibres above are nonzero and carry the actual Q checks, but their exact restrictions make their adelic deficits vanish, or reduce to arbitrary scalar counts. A valid new construction needs a nonzero verified object encoding **simultaneous cross-key/prefix incidence** such that (i) a common lower bound for H is forced by ordinary PV source structure or a genuine hardness assumption, (ii) a local p-adic transformation applies to the *same* object without trivializing it or changing the raw semantics, with non-scalar precision, (iii) the global coefficient norm is bounded independently of arbitrary witness-padding multiplicity/actual log history growth, and (iv) the N-copy errors stay o(N) uniformly in growing history alphabets. No such source-specific transformation derived here, and no claim NP≠coNP/PH independence is proved. This is a concrete exact failure mode, not generic tensor-rank analogy.

Primary sources checked locally at pinned PDFs: [ADL, Theorem A.1(1)–(3)](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/Adelic-comparison-for-tensors-and-Hodge-filtrations-December-11-2026/paper.pdf), [SIM, Theorem 1.3](https://github.com/openai/math/blob/25d68c071b4859f800ddbe07a3d51f37830104d2/preprints/Simultaneous-adelic-comparison-and-arithmetic-tensor-geometry-December-14-2026/paper.pdf), [ERH Theorem 4.2](https://github.com/openai/math/blob/0a7d702ba75db81ba09de7600adeefcd637588c1/preprints/The-extended-Riemann-hypothesis-for-Dedekind-zeta-functions-December-11-2026/paper.pdf). Scope/implications of four forms: [Eto arXiv:2612.39031v1 §9/Appendix G](https://arxiv.org/html/2612.39031v1). This uses their local direct-sum and actual product inequality for admitted geometric functionals, not an unproved ATG axiom. Independent finite controls in check.py validate Boolean factor and precision arithmetic; no new Lean replay or complete native proof. No push.
