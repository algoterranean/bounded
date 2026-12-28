# Cycle 1094 — geometric total-search principles and proof-strength boundaries
**Date:** 25 December 2026. **Status:** paper-level mathematical theorem/proof candidates, independently derived and finite-tested; new Lean encoding and bounded-theory proof audit pending. Existing Cycle 1093 source hashes preserved.

## G1094A: Short normalized rank-one kernel points

### Uniform input and witness

Fix a canonical dense encoding I=(q,n,m,A) where q≥3 (no primality test in the uniform legality predicate), n≥1, ℓ=bitlength(q), m≥nℓ+1, and A is an explicit n×m matrix of canonical residues in Z/qZ. Each dimension is bounded by the input word length. The well-formedness predicate, entry addressing, modular arithmetic and witness check are polynomial-time. Malformed inputs admit a designated zero dummy certificate. On legal inputs a witness W is an explicit symmetric matrix with d=3m+1 rows/columns, entries canonical q-residues, ordered coordinates (0,z_i,t_i,u_i). Its bit length is O(m²ℓ).

Define GeoPure(I,W) by:
* W_00=1, W_ij=W_ji and W_ij=W_i0 W_0j for all i,j (mod q);
* W_0,t_i = W_z_i,z_i; W_t_i,z_i = W_0,z_i for every i;
* Σ_i A_ri W_0,z_i = 0 for every r;
* Σ_i W_z_i,u_i = 1.

Define GeoLit by additionally requiring every W_0,z_i in {0,1,q−1}. Both are bounded polynomial-time verifiable search relations. Let Γ_Pure and Γ_Lit assert uniform totality over all I with the explicit polynomial word bound. In the one-sorted PV language, encode each checker by a fixed PV characteristic function, yielding universal-bounded-existential statements; the actual syntactic implementation is a new Lean target.

### Proof: exact collision equivalence for GeoLit, prime specialization for GeoPure

Given distinct Boolean x,y satisfying Ax=Ay, let z=x−y modulo q, t_i=z_i², choose the first differing coordinate j, put u_j=z_j and all other u_i=0. Then z_j²=1 over any Z/qZ. Let v=(1,z,t,u), W=vvᵗ. Each equation and the literal constraint follows directly. The operations are polynomial-time and use only bounded loops and ring identities.

Conversely, from GeoLit read z_i=W_0,z_i. The normalized rank condition proves W=vvᵗ for v=W_0,*; the nonzero chart equation ensures some z_i≠0. Set x_i=1 iff z_i=1, y_i=1 iff z_i=q−1. These are distinct Boolean vectors and satisfy x−y=z mod q, so Ax=Ay. Thus GeoLit is exactly equivalent to the restricted linear modular collision principle, with explicit two-way polynomial witness maps (not yet a closed derivation in the project's binary PV calculus).

For prime q>2, GeoPure already implies ternarity: t_i=z_i² and t_i z_i=z_i imply z_i(z_i−1)(z_i+1)=0. Fields have no zero divisors. No internal prime predicate or uniform field inverse is needed for totality, since the forward lift works over arbitrary moduli.

Composite caution: q=8, n=1,m=5, A=0, z=(3,0,…), t=(1,0,…),u=(3,0,…), W=vvᵗ satisfies GeoPure but violates GeoLit. Therefore the pure and literal statements cannot be identified over composite moduli.

### Positive provability target

Pack n residues into ℓ-bit blocks, define a=2^{nℓ}, and feed the first nℓ+1 Boolean bits into the linear map with zero-padding up to m. This realizes a uniform polynomial-time map f_A:[0,2a)→[0,a). The power of two a itself has nℓ+1 bits, and hence is a feasible term of the explicit input size. Injective weak PHP for PV functions (iWPHP(PV)) provides distinct domain elements with equal output (out-of-range alternative ruled out by the fixed-width packing). The lift gives Γ_Lit and hence Γ_Pure.

Claim at the standard bounded-arithmetic presentation level:
PV₁+iWPHP(PV) ⊢ Γ_Lit and Γ_Pure.
A stronger induction theory proving the required iWPHP instance, such as T₂², proves them as well. Reference: [Maciel, Pitassi and Woods](https://doi.org/10.1006/jcss.2002.1830). Internal range proof, bit-block extraction and rank-packing proof are the first formalization targets; distinguish them from the previously checked fixed-prime compiler.

### Conditional nonprovability, including the surjective weak PHP extension

Assume average-case SIS hardness against randomized polynomial-time algorithms for suitable growing prime moduli q=q(n), e.g. primes of size n^5 to 2n^5, m=2n bitlength(q), and bound β=m (a conservative bound greater than √m). The hardness assumption means no randomized polynomial-time algorithm can find with nonnegligible probability, for the uniform random matrix A, a nonzero integral z of norm ≤β representing a modular kernel point. This hypothesis is explicit rather than derived from P≠NP; [GPV 2008](https://doi.org/10.1145/1374376.1374407) provides lattice-hardness context. One may instead assume the required SIS hardness directly.

If S₂¹+sWPHP(PV) (sWPHP is the surjective/dual weak pigeonhole principle, often dWPHP) proved Γ_Pure, Wilkie's witnessing theorem yields a randomized polynomial-time witness procedure successful with high probability on every legal I. Jeřábek 2007, Theorem 2.3, states exactly this consequence for Σ₁ᵇ relations. On the hard prime instances, project z from W, use representatives −1,0,1, and obtain nonzero integral vector of norm ≤√m≤β. This contradicts SIS hardness. The same reasoning applies to Γ_Lit.
Thus, conditionally:
* S₂¹+sWPHP(PV) ⊬ Γ_Pure and Γ_Lit.
* PV₁ ⊬ Γ_Pure and Γ_Lit. Under deterministic SIS hardness the latter conclusion already follows from ordinary PV witnessing. The true universal PV theory likewise cannot prove the totality sentence by Herbrand witnessing for its quantifier-free verifier.
* Both are standard true, so soundness excludes proofs of their negations in these theories. This is conditional two-sided independence; the hypotheses are not results of this project.

This is a separation of proof-strength regimes via a geometric sentence, not a general claim that arithmetic with arbitrary surjective and injective extensions is strictly ordered. T₂¹ provability of this restricted linear collision principle is unresolved by this argument. q=3 is an important control: all field residues are ternary, and ordinary nullspace extraction is efficient, so the growing-modulus assumption cannot be silently replaced by a fixed modulus.

Primary sources: [Jeřábek 2007](https://users.math.cas.cz/~jerabek/papers/wphpvar.pdf) (Theorem 2.3 and prior cryptographic separations of WPHP variants); [Ajtai 1996](https://eccc.weizmann.ac.il/report/1996/007/); [SIS lattice context and GPV 2008](https://doi.org/10.1145/1374376.1374407); [Sotiraki, Zampetakis and Zirdelis, PPP-completeness and cryptography](https://arxiv.org/abs/1808.06407). The proof does not establish first separation of WPHP variants. Novelty depends on the exact geometric witness and internal classification, especially extension to constrained SIS.

## G1094B: Normalized rank-one local search

Paper IV's kernel-checked theorem PaperIVBalancedOriginalLOC1085.internal_original_loc_sparse is an equivalence for supplied relational rows, without universal acyclicity or totality. A universal geometric existence statement for arbitrary such rows is false. Use the typed, acyclic specialization (PaperIVBalancedTypedLOC1087.typed_certificate_optimal and PaperIVBalancedTypedSparse1087.typed_sparse_target). Retain the original description I=(N,C) as part of the problem input, or I together with the verified canonical compiler output G(I). A bare arbitrary sparse coefficient matrix need not encode a total search problem or admit efficient inversion.

Define WF(I) using dense explicit dimensions, unique driven-wire assignments, predecessors earlier in order, pinned chart bit, and explicit successor and cost output selectors. Γ_LOC says every WF input has a polynomial-bit normalized rank-one matrix W for the canonical sparse system G(I), and malformed inputs have a fixed dummy. The paper's dense polynomial bounds (O(n^6) coefficient word and O(n^4) matrix word for n=|I|) suffice.

### Standard PLS completeness proof

A general PLS problem has a feasible-state predicate F, an initial feasible state s0, a polynomial successor N preserving feasibility, and bounded nonnegative integer cost C. Extend the state space to all bitstrings using total circuits:
* C'(s)=C(s) for F(s), and a sentinel 2^k above all genuine k-bit costs otherwise.
* N'(s)=N(s) for feasible s, and s0 for infeasible s.
An infeasible state has an improving successor, so every no-improvement state is feasible. On valid PLS data its projection is a genuine local optimum. Compile these acyclic circuits with the Paper IV AND/XOR chart and sparse construction. Read back the state and evaluations from a normalized witness. Conversely, given the tagged description I, take an optimum of the cost circuit among all bitstrings by standard PLS, evaluate the three needed circuit traces, and lift to W by the existing compiler. This shows completeness for PLS under polynomial-time witness-preserving reductions. It does not establish PLS membership for arbitrary untagged coefficient matrices.

### Proof-theoretic classification candidate

T₂¹ proves existence of a minimum attained cost by its bounded minimization/induction principles; evaluate the polynomial-time circuits at that minimizer and compile the witness. For a direct bounded induction argument under no optimum, prove every state cost ≥b by Π₁ᵇ induction on b: a state costing b would have an improving neighbor costing <b, contrary to the induction hypothesis. Apply up to the explicit cost bound to contradict any state. Requires uniform parser and in-model evaluation/compiler proof.

If PV₁ were to prove Γ_LOC, its witnessing theorem would give a polynomial-time procedure recovering W, and hence an FP solver for PLS. Assuming PLS⊄FP, Γ_LOC is not provable in PV₁ and standard truth excludes its negation. Thus candidate classification:
T₂¹ ⊢ Γ_LOC; PLS⊄FP ⇒ PV₁ ⊬ Γ_LOC and PV₁ ⊬ ¬Γ_LOC.

Ordinary P≠NP does not imply this PLS assumption. Independent sufficient conditional foundations include [Hubáček–Yogev](https://eccc.weizmann.ac.il/report/2016/063/revision/1/download/) (CLS hardness from cryptographic assumptions) and [Lombardi et al.](https://eprint.iacr.org/2022/1272.pdf) (UEOPL hardness under decision LWE and iterated squaring). [Buss–Krajíček](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/Si2Ti2sep/index.html) gives the established PLS bounded-arithmetic correspondence. Novelty arises from exact geometric totality and characterization, not PLS itself.

## G1094C: Identity-successor reversal (unconditional weak theory target)

Restrict to N(x)=x, arbitrary well-formed acyclic AND/XOR cost circuit C, one output sufficient. Every state is locally optimal. Call the geometric totality sentence Γ_id. The proposed exact equivalence over V⁰ is Γ_id ↔ MCVP (monotone circuit-value collection, the TV⁰ axiom).

For reverse: input B topologically indexed monotone circuit with input bits a, compile C ignoring a dummy state using pinned chart 1, input rows chart AND chart (1) or chart XOR chart (0) determined by each given bit. For every OR row use u XOR v, u AND v, XOR the pair; AND rows may be padded into fixed-size blocks with safe copies. Fixed-index blocks and predecessor renaming use only bounded arithmetic and comprehension. N is identity. Under the internal compiler equivalence W supplies a genuine C valuation; project the final block wire for every B gate to get the entire B evaluation trace, not just the last bit. Forward: TV⁰ evaluates acyclic C, use any state, N=id, repeat C trace for next state, and lift via Paper IV.

On completion, Γ_id is a standard-true geometric principle independent of V⁰ and each fixed prime-modular system not proving MCVP, by the known opposite-prime circuit separations. A suitable exact equivalence could transport nonprovability to proper trace-hierarchy members that fail MCVP; this must be verified per theory, not claimed for every intermediate theory. This is a concrete unconditional geometric reversal, but not an unconditional PV₁ separation. The crucial new work is a literal V⁰-representable marked MCVP-to-typed compiler, bounded trace evaluation and readback, and the in-theory interpretation of Paper IV's internal normalized rank equivalence.

## Verification and next cycle

Independent C1094A Python controls: 624 round-trip lifted rank witnesses across prime/composite q and dimensions n=1,2; 1,248 explicit corrupted certificate rejections; 56 field-root checks; composite defect and q=3 control. Reproducible: python results/G/cycle1094_geo_sis_controls.py. These are finite controls only, not a Lean proof. All 6,668 preexisting manifest entries checked unchanged after extraction and after new files. The cloud environment does not currently have the pinned Lean 4.26.0 toolchain; a GitHub release connection was attempted and timed out on the asset host. Reinstall or use an available configured environment in the next loop before claiming any checked Lean work.

Prioritize:
1. implement GeoSIS codec, lift and literal projection uniformly in Lean (over explicit modular residues), exact witness bound and packed collision range;
2. independently audit prime specialization and the parameter-specific SIS assumption, and implement the positive iWPHP proof in the actual presentation;
3. formalize fixed-block identity-successor circuit-value reversal, then uniform PLS input/upper proof;
4. investigate constrained SIS/weak-cSIS PWPP completeness and a full geometric-iWPHP reversal only after these close;
5. distinguish a meaningful new geometric upper/lower characterization from prior generic witnessing reductions. Do not edit or publish new results in the public bounded repo without a fresh request.

