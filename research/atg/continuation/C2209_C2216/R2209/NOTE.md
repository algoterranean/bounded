# R2209 — Actual cyclic source-receipt constraint, digit-square degeneration and topology separation invariant under canonical quotient

Continuation of R2201 (tag-specific diagonal), L2206 (arbitrary genuine fixed-prime residual Val minor), R1436 (canonical actual short section), and ROOT2199 (loss-free grouped fixed-prime interpolation). This gives a genuine **non-diagonal, source-dependent** tensor level-set with a strict three-edge triangle wire-cost advantage over every two-edge three-party tree. It removes the need for a raw tag identity or high density of positive witness crosses. All claims concern a selected cyclic relation of actual supplied sections; the original ordinary PV proof is not asserted to generate these cycles or an all-block representation automatically.

## 1. Genuine residual inputs and two-sided actual positive receipt transport

Fix an arbitrary fixed FP SAT-preserving, polynomial-output canonical map K and honest fixed FP solved-region predicate/decider B, with polynomial lengthwise parameter advice. Under PH noncollapse, L2206 uses nonuniform actual witness-column advice to show that for every fixed prime p the literal residual Val matrix has superpolynomial rank infinitely often (against every fixed polynomial bound). Select a square nonsingular minor V of size L at such a length n, with distinct actual raw formulas F_i and distinct actual marked assignment words w_j, i,j∈[L]. Pair row/column indices by any fixed enumeration of this minor (we do **not** require V_ii=1). Choose actual owner O_j among selected formulas with Val(O_j,w_j)=1. Owner formulas may repeat. Under the fixed hypothetical safe winning W_s of R1436, the supplied owner witness w_j gives full genuine canonical passing source section Sec(O_j,w_j); write Z_j for it. This implication is conditional on that fixed source, not existence of an arbitrary deterministic SAT solver.

For every crossed pair (i,j), actual bit b_ij=Val(F_i,w_j) ∈{0,1} is fixed FP in explicit input/witness. To avoid constructing a fictitious negative proof when b_ij=0, use **positive disjunction transport** of R1436: form literal marked raw B_ij=F_i∨O_j with disjoint renamed variables and selector bit. Choose actual marked assignment a_ij setting selector to left precisely when b_ij=1, placing w_j in the selected component and fixed zeros on inactive coordinates. This is valid on B_ij since left selected only if verified and right owner is always genuinely valid. The exact CNF guard clauses add ¬selector∨C for each left clause C and selector∨D for each renamed right clause D; ensure selector occurs even on empty components (a tautological selector clause suffices). Native unary naming overhead is polynomial. A supplied full section Sec(B_ij,a_ij), under the same fixed W_s's construction, is thus an actual genuine passing translated history for every pair; alternatively a fixed actual immediate-YES program provides a direct historical Q packet using a_ij. Record a local checked label

    ρ_ij=(F_i,O_j,w_j,Z_j,b_ij,B_ij,a_ij,Sec(B_ij,a_ij)).

The actual branch selector records b_ij and must be checked against literal original Val; no claim that an owner-branch witness says F_i is UNSAT, nor that a hypothetical W independently chooses our selector. The direct always-YES control uses genuine actual old Q packets in place of hypothetical full sections. The selected ρ's are injective in (i,j) since they retain distinct F_i and w_j, even if owner/disjunction/other fields repeat. They contain polynomially many actual bits in n for the fixed R1436 section (and the simple native control); no need for hidden unmaterialized history.

Use a scalar indexing label L_i=(F_i,O_i,w_i,Z_i) carrying **both** row and column data, from the chosen residual minor, not an artificial tag bit. Cyclic index matching is between these catalogue entries. There is no assumption row F_i satisfies its same-index witness w_i; nor that the catalogue of L entries can be enumerated/encoded as polynomial advice. For local map evaluation the actual data of an input edge label are supplied and charged in bit length, and the map needs only two such labels. This is an external finite tensor network width statement (alphabet cardinalities), not a claim about physical transmission of a succinct ordinal i with free lookup of its record. No assumption arbitrary SAT-preserving K supplies witness transport for new B_ij; we use actual original raw disjunction with supplied witness, and retain actual selected residual K-images F_i. B_ij itself need not remain canonical.

## 2. A genuine cyclic, nonlocal status-total slice

For each triple (i,j,k)∈[L]^3 consider the three crossed statuses b_ij,b_jk,b_ki. At least one d∈{0,1,2,3} satisfies

    |E_d| ≥ L³/4,
    E_d={(i,j,k): b_ij+b_jk+b_ki=d}.

This is four-bin pigeonhole, valid even if V is a permutation (sparse) or dense; all three components are actual, independently checked cross-validities, not one true index and a dummy coordinate. We need not locate d or the minor effectively from a succinct input. Define actual cyclic receipt tensor over integers

    T_d = Σ_{(i,j,k)∈E_d} e_{ρ_ij} ⊗ e_{ρ_jk} ⊗ e_{ρ_ki}.

This is generally not a diagonal tensor: adjacent parties share only one catalogue coordinate, and every party's own label contains a genuine source receipt selected by its own crossed pair. Each all-party tuple has coefficient 1 or 0; if d=1 or2 the condition is a global count level, not a single fixed tuple of local status predicates. Particular data may degenerate (e.g. only one contributing pattern), so no universal assertion that the constraint cannot be directly factored in another way.

### Triangle with real local status bits, and exact lowest coefficient

Take edge alphabets [L]×{0,1}, size 2L each. At the three parties visible pairs are ((i,c),(j,a)), ((j,a),(k,b)), ((k,b),(i,c)). Each party verifies its **outgoing** bit against actual Val on its own pair; otherwise its local map is zero. Thus on consistent nonzero terms a=b_ij, b=b_jk, c=b_ki, with each shared bit charged actually as one bit on the corresponding edge. Party 1 outputs ρ_ij times t^{w(d,a,c)}, party2 outputs ρ_jk times t^{w(d,b,a)}, party3 outputs ρ_ki times t^{w(d,c,b)}, where the polynomial local weight is

    w(d,a,b)=(d−a)²+2ab.

The exact GLN square identity on a consistent nonzero triple is

    w(d,a,c)+w(d,b,a)+w(d,c,b)
       = 2d² + (a+b+c−d)².

All local exponents are nonnegative integers; global exponents lie between 2d² and 2d²+D with D=max(d²,(3−d)²)≤9. The coefficient of degree **exactly** e=2d² in the polynomial local image of the plain three-wire triangle is T_d, because minimum occurs precisely at global status total d. Edge indices and bits are uniquely reconstructed for any selected tuple of actual labels, so there is no hidden multiplicity or cancellation. This is a real nonlocal lowest-weight degeneration involving actual source-receipt status constraints. It differs from R2201's artificial tag matching and from checking only one crossed witness.

For a fixed local pair of explicit genuine input labels, computing b, B, valid chosen assignment and Sec is FP conditional on fixed W_s (direct control unconditionally). Computing local exponent from three-bit arithmetic is constant time. No relation to an unpaid externally fixed native clock exponent; the degeneration degree is at most 27 and the underlying direct controls have fixed paid unary clock. Actual full input/receipt fields charged, not supplied as abstract hidden oracle values.

## 3. Loss-free fixed-prime tensor-power transfer, including interior level

For r explicit copies, group all copies per party. All resulting coefficient polynomials have common factor t^{er}, and residual degree≤M=Dr≤9r. The constant coefficient after dividing by that common factor is exactly T_d^⊗r; nonzero weight gaps on different copies cannot cancel, being squares. This is important for interior d=1 or2: extracting a raw coefficient by total status alone would allow mixtures between copies and would NOT generally recover the tensor power of the selected same-d level. Nonnegative squared deviations solve precisely that ambiguity.

Use ROOT2199's ring R over B=Z/p^s with m minimal ≥1 satisfying p^m≥M+2. Pick M+1 pairwise distinct nonzero residue nodes, each a unit and each difference a unit. Interpolate constant coefficient on the quotient polynomial of degree≤M; absorb the unit t_j^(−er) and Lagrange scalar L_j(0) into final local map at each evaluation. No p division or loss of original precision; coefficients exist over B after ROOT2199 grouped-leg base projection. Each of M+1 evaluations yields at most m² base-ring restrictions (three grouped parties). Hence T_d^⊗r is a sum of

    K_r=(Dr+1)m²

exact base-ring local restrictions of the r-copy original triangle, polynomial in r for fixed p. This is a genuine constant-degree source-dependent GLN degeneration with loss-free extraction. It avoids explicitly expanding all `binom(3,d)^r` branches of the naive per-copy local-status-pattern sum for interior d, but is NOT a lower bound on all alternative decompositions; for d=0 or3 direct projection suffices and some interior data can have simpler representations. The actual coefficient semantics is checked from explicit Val and genuine owner/disjunction sections, not assumed from general proof syntax.

As R2201, glue branch indices on all three triangle edges, local adjacent equality ensures one consistent branch, obtaining one exact base-ring triangle realization of T_d^⊗r with total wire dimension product ≤ K_r³(8L³)^r. Descriptors have polynomial bit length in supplied complete labels, explicit r, precision s and local arithmetic data; aligned catalogue domain/membership still externally specified, and no polynomial-size materialization of the full output tensor claimed.

## 4. Actual flattening ranks, tree lower bound and strict topology gain

For each party, consider flattening T_d into rows indexed by its pair label and columns indexed by the pair of other-party labels. For distinct first-party rows ρ_ij ≠ρ_i'j', their nonzero column supports are disjoint: matching other two labels ρ_jk,ρ_ki uniquely determines both i and j by injectivity. Every nonempty row has a 1 entry. Therefore rank over any field is exactly the number R_1 of distinct present first-party pairs. By symmetry rank for each other party is R_2,R_3. At most L triples of E_d share any one fixed cyclic pair projection, giving

    R_a ≥ |E_d|/L ≥ L²/4, for each a.

This argument is actual incidence, not a guessed low-rank matrix or an identity tag. Every two-edge tree with these three external parties exactly realizing T_d over B=Z/p^s has edge product ≥ (L²/4)²=L⁴/16: reduce to F_p and use cut-rank bound separately at both leaves. Powers multiply those ranks over F_p, so for T_d^⊗r every such tree has product ≥(L⁴/16)^r. Our triangle bound K_r³(8L³)^r is strictly smaller for every fixed L>128 and sufficiently large r, since tree/triangle asymptotic ratio per copy is ≥L/128>1 and K_r is polynomial. Ordinary rank of each flattening remains high; the improvement is genuine wire topology cost for this specified actual relation, not a rank reduction of an arbitrary source.

The robustness matters: under PH noncollapse L2206's fixed-prime residual Val minor size L beats every fixed polynomial infinitely often for **any selected fixed FP canonicalization and tractable-region excision**. Therefore such residual genuine owner data with L>128 are available externally on infinitely many lengths even if the quotient strips all artificial tag shells. No density conjecture about positive Val crosses is needed. The original residual F_i and w_j are retained as actual source-related fields; arbitrary later projections dropping certified labels may collapse this tensor, so no assertion of invariance under arbitrary quotient of the FINAL full history labels. Nor does rank theorem guarantee efficient production of the catalogue, d, or owner witness for a random raw input.

Moreover every realization on a fixed three-party topology with all wire dimensions polynomial in n would violate these superpolynomial rank lower bounds on sufficiently large selected lengths, regardless of use of coefficient extraction if the number of summed restrictions and their factor widths are polynomial and the exact target covered. This is a source-architecture obstruction only, conditional on coverage. Arbitrary ordinary PV₁ proof may never traverse the three cyclic crossed pairs; it may not supply locally separable history maps or their polynomial bounds. Our supplied disjunction receipts do not certify unsatisfiability of any raw F_i. This theorem therefore is not conventional P=NP/P≠NP independence, but gives a robust real source-dependent geometry target for the GLN method and a concrete strict topology benefit under exact p-integral constraints.

## 5. Verification

Eleven named standalone Lean checks (6 axiom-free, remaining standard axioms only) prove square identity, minimum and exact status count, degree bound, four-count pigeonhole, recovery of each pair from the other two, positive owner-branch Boolean validity, recorded status equivalence and coherent branch equality. Extension interpolation and grouped descent use ROOT2199's prior proof. Python uses actual L2206 canonicalizer/parser, actual GF_p nonsingular minors, original full G2012/G2004 native immediate-YES owner receipts and explicit literal disjunction receipts. It tests genuine actual chosen selector assignments, literal Q/Val, distinct actual labels and every cyclic output at all four levels; tests disjoint supports and counts, reduced degree unit-node extraction over fixed-prime exact extension arithmetic and m² grouped descent. These direct native controls are smaller than the paper-level conditional full Sec and do not verify a hypothetical W. No bare PV object compiler/independence assertion. Local only, no push/commit.

Finite replay: three actual GF_p rank-8 minors, p=2,3,5; 24 genuine owner receipts, 192 real disjunction Q receipts, 384 explicit Val checks, 1,536 cyclic triples across chosen actual minors and 6,144 degree/level checks, 1,233 cumulative distinct flattening rows, largest complete actual packet 2,834 bits. Majority levels 0 and 1 both present in these fixtures. 1,008 exact full-precision lowest-exponent extraction checks and 8,064 grouped descent checks across p=2,3,5, s=1,3, r=1,2,3 and d=0..3. No large amplified array materialization.
