# Paper IV — Tensor Geometry, Computational Complexity and Independence
## Proposed manuscript (Cycle 1077 research scope; drafts and checked results distinguished)

The job is not to add further geometric recodings of already proved statements.
It is to identify where geometry intrinsically constrains representability,
where a polynomial-size certificate still needs more computational power, and
where a compact algebraic description is not an efficient computational interface.

### Flagship theorem structure

**A. Sharp geometric extension-degree bounds.** Over F5 the homogeneous
squaring chain of N equations on P^N has all geometric points in one
Frobenius orbit of degree 2^N; all are transverse. For fixed tame degree d
and suitable field this gives d^N (PI977). The 2-local matched P1 problem
always has a common degree-at-most-two extension point, whereas 3-local
critical matched chains can require degree 2^N (PI987). On mixed P1/P2
factors even binary path constraints can require degree 2^N (PI1016);
the path field-degree theorem and flat F5 coefficient-record independence
in V0 and TV0 are already fully checked
(FivePowerPath, FiveRecordModel, FiveRecordConsequences).
The general geometric claims should cite classical intersection/Bézout
and prior QSAT transfer work, not claim novelty of these ingredients.
The entire 2-local matched graph algorithm still needs literal graph
decomposition and local certificate transport, despite the new cycle solver.

**B. Balanced geometric witness independence.** Over F2, use coordinates
t,z_(i,a), with z²=tz, exactly one state, prescribed initial row and forbidden
transition products; t≠0 since t=0 forces every coordinate zero. The normalized
chart t=1 has a unique solution for each binary word and modulus q, encoded
equivalently by rank-one W=vvᵀ. In bare V0 the explicit marked single
matrix certificate is equivalent to the modular prefix theorem. For distinct
primes p and q the actual literal rank-only statement is unconditionally
independent of the theory with all fixed p-power prefix grants (and of the
rank-only-powers theory); RankOneModIndependence kernel checked.
This is polynomial-balance, not exponential storage. The known modular
lower bound is not the novelty. Independently, ordinary sparse PLS and
PPA_p point totalities are conditional at P-endpoint on PLS⊄FP/PPA_p⊄FP.
Cycle1077 makes the sparse-copy construction more exact: generic homogeneous
quadratic row splitting, duplicate occurrences, point correspondence
and incidence bound. Do not assert an end-to-end bounded witnessing theorem
until the original semantic search reduction and literal model interface
are constructed.

**C. Representation robustness and counting lower.** For the sharp
binomial extension degree D=d^N, full coefficient lists cost ≥D whereas
tower depth h with positive integers b_i summing to N costs Σd^{b_i}≥
h d^{N/h}; balanced block sizes attain within factor d. This is a syntactic
degree-list model, not a universal optimum over symbolic syntax.
Even the single exact no-wrap coefficient in a compact prescribed tower
is Mod_pP-complete at each fixed characteristic, and uniformly across
small primes #P-hard under polynomial-time Turing reduction (PI997).
Koiran–Perifel already prove general arithmetic-circuit coefficient
hardness; the contribution is the exact special tower interface and
its limitations. Cycle1077 checks actual polynomial expansion and
modByMonic no-wrap, duplicate-preserving indexed-mask equality,
exact digit injectivity and positional addition, unique 3CNF clause
slack, and explicit bijection of valid per-column selections with satisfying
assignments. Literal row-weight construction and uniform complexity
class/witnessing bridge remain manuscript-level. This cannot show that
every compact geometric encoding is computationally hard, nor that
the special sharp-degree generator point lacks a short proof.

**D. Stationary tensor representations and exact relation ideals.**
For the fixed rotation sequence use its polynomial-time actual index
checker and explicit periodic approximants; the classical Liouville
slope has only unary-index cut independence, with a binary-index
refutation bound, whereas an explicit ultra-Liouville variant covers
both. A nonstandard finite d-dimensional stationary MPS can
represent all retained values though the standard word has infinite
Hankel rank. E1005's fixed pair of explicit series is standardly
algebraically independent, but in the canonical cut has complete
translated relation ideal ( (Y₂-a)^2+(Y₂-a)-Y₁^3 ). The nonstandard
translation a is essential; no fixed standard false relation turns true.
The ordinary genus-one curve cannot be rationally parametrized.
Cycle1077 actual finite coefficient root and square, norm/mismatch and
stationary H=AB witness kernels are checked; literal series checker,
growth/rational approximant lower, full nonstandard cut and formal
independence not yet kernel checked. These are candidate manuscript
claims under independent proof audit, not headline formalized independence.

### Proposed paper composition

1. Introduction: distinguish geometric degree, witness bit length, computational
   cost, deductive strength and the exact old-language certificate.
2. Prior Research: Cook–Nguyen and Cook–Fontes; Smolensky; classical
   Bézout and finite-field extensions; Jalali–Ježil; Aldi–Gharibian–Rudolph;
   Göös–Kamath–Sotiraki–Zampetakis; Koiran–Perifel; classical
   weighted automata/Hankel and Artin–Schreier theory. Cite primary literature.
3. Flat geometric certificates (standard sharp degree theorem, locality, proof
   model and exact checked literal F5 sentence; include picture of Frobenius orbit).
4. Balanced certificates (rank-one normalized chart, equivalent prefix,
   literal nonproofs; compare PPA/PLS, conditional separate).
5. Compact descriptions (tower depth, no-wrap coefficient, exact reduction and
   witness consequences; show flat list vs tower vs coordinate query).
6. Model-dependent geometry as a clearly scoped secondary section or separate
   paper if full model audit is lengthy.
7. Limits, reproducibility crosswalk and future work.

No claim of general P≠NP independence, unrestricted tensor-rank lower,
all encodings of point existence, or certified novelty. Papers I–III frozen.
