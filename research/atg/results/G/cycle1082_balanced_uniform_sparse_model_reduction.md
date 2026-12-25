# G1082 — Complete uniform rectangular sparse-rank reduction in arbitrary bare V⁰ models

## 1. Exact model-level reduction (main result)

C1081 built actual marked emitted coefficient data and an implicit copied-vector witness, but left literal row coverage, legality, sparse incidence and final row-checker matching open. C1082 discharges these interfaces for the rectangular compiler. All constructions and equivalences below hold in **every model of bare V⁰**, with nonstandard numerical dimensions permitted. No FP closure, oracle, division totality assumption, or variable-size count/rank graph is imposed.

Input: an actual coefficient array with original coordinate indices 0..r, m rows, three optional monomial slots per row, and one actual unit-coefficient pair at most per slot. Require at most three distinct variables in any original row; original coordinate occurrence degree is unrestricted. Chart normalization fixes coordinate 0 to one. Write d=r+1. The compiler creates D=(m+1)d coordinates (one complete root row plus one copy per original row/variable) and q=m+md equations. Every old source row uses its own copied coordinates; each equality row joins one coordinate of consecutive rows by its two squares. Unlike the linear-size deduplicated standard compiler, this rectangular construction is designed for uniform bounded comprehension without variable incidence ranking. The polynomial dense output coefficient word has 3qD² data positions and one separate marker.

In arbitrary V⁰ models:
- Actual bounded induction proves rectangle quotient/remainder coverage, including all target rows and coordinates. No unproved division step remains.
- Every legal target slot has the exact old copied source monomial or one of the two equality squares; marker separation and row uniqueness are proved in the source model.
- Generic literal emitted rowChecks is equivalent to the actual implicit copied row checks together with adjacent-coordinate equality-path coherence. This covers every target row.
- Literal input well-formedness is preserved. Source row width ≤3 transfers by occurrence-map injectivity. A link row touches only its two endpoints. Every output coordinate belongs to at most three equation rows: its incoming link, outgoing link, and at most one old copied source row. A direct bounded model four-distinct incidence argument proves the target literal sparseInput formula. No hidden coordinate counting or ranking.
- A genuine output dimension and marked coefficient word exist by V⁰ comprehension. The entire actual emitted normalized vector witness condition is equivalent to the original input vector witness condition, and C1079's V⁰ literal vector/rank equivalence transports it to sparseRankOnly.

The headline Lean theorem uniform_emitted_sparse_reduction gives the actual output dimension/word, exact emitted semantics, literal input legality and sparse incidence formulas, plus
 Holds M outputEnvironment sparseRankOnly ↔ Holds M sourceEnvironment vectorOnly
for every legal width-three input in M. It is not a standard-only reduction and not a proof with the desired compiler correspondence as an assumption.

## 2. Closed totality and proof-theoretic scope

The actual closed FullFormula WidthTotalClosed universally quantifies two numerical parameters and one source input string and asserts normalized vector feasibility for every legal width-three source. SparseRankTotalClosed asserts the analogous normalized coordinate-only rank feasibility for all legal three-way sparse inputs. The exact semantic equivalence totality_equivalence holds in every bare V⁰ model; a source countermodel transfers nonproof in either direction for any theory satisfied by that model, without compiler premises. No syntactic completeness result for this proof calculus is assumed.

**Critical negative control:** unrestricted legal homogeneous point feasibility totality is false in the ordinary standard model. The Scope module explicitly constructs the single-chart-coordinate legal width-three system chart²=0, which cannot have chart=1; it proves both closed unrestricted totality formulas false in the standard canonical model. Thus these closed equivalences supply a precise generic compiler/transport theorem, not a new independence theorem for a standard-true totality assertion. For complexity-theoretic applications one must restrict to a syntactically specified always-feasible source family, such as typed normalized LOC instances, and construct the corresponding actual bounded model/derivation.

## 3. Ordinary standard LOC solver bridge

The C1080–1081 finite compiler and standard literal witness decoding now give a concrete promised-feasible sparse-rank solver contract: any function returning a genuine rank point on inputs with an actual sparseRankOnly witness yields a genuine local optimum of the original two-circuit LOC instance, via the actual marked coefficient word and first-row/root decoder. There is no assumption that the solver solves infeasible arbitrary systems and no semantic premise replacing the compiler. Exact polynomial size bounds are checked for the actual emitted standard coefficient word and matrix witness; this is not a full bit-runtime formalization or an internal bounded-arithmetic LOC compiler theorem.

Remaining high-value task: internalize the entire typed LOC circuit generator and normalized compare/mux/fixed-point construction in bounded arithmetic, then connect its standard-true totality to known witnessing or an actual weak-model omission. The uniform rectangular sparse-rank stage proved here can be used as a final compiler. No unconditional PLS hardness, P≠NP, PV₁ result, or T₂¹ separation is claimed.

## Frozen evidence

Pinned Lean 4.26.0 / Mathlib 4.26.0, 10 compiled modules, 57 named theorems:
- PaperIVBalancedCoverage1082 (5): literal bounded quotient/remainder coverage, target rows/coordinates and dimension.
- PaperIVBalancedSlots1082 (7): exact emitted source/link slot semantics, row injectivity.
- PaperIVBalancedRows1082 (8): source and equality row semantics, actual literal emitted-row equivalence.
- PaperIVBalancedInput1082 (3): target literal slot legality, input wellformedness.
- PaperIVBalancedIncidence1082 (4): exact occurrence relation, three touch-row cases, four/three obstruction.
- PaperIVBalancedSparse1082 (4): actual literal row width, coordinate degree, full sparseInput.
- PaperIVBalancedUniform1082 (6): end-to-end actual all-model uniform coefficient compiler and sparse-rank/vectors equivalence.
- PaperIVBalancedTotality1082 (10): actual closed totality formulas, environment invariance, exact model-level equivalence and conditional nonproof.
- PaperIVBalancedSolver1082 (4): promised-feasible standard LOC solver decode, actual polynomial sizes.
- PaperIVBalancedScope1082 (6): explicit legal chart contradiction and standard falsity of unrestricted totality.

Axiom inventory PAPER_IV_BALANCED_AXIOMS_1082.txt, source SHA256 PAPER_IV_BALANCED_1082_SHA256SUMS.txt. Independent publication novelty assessment still required. Primary prior PLS context: Johnson–Papadimitriou–Yannakakis JCSS 1988 DOI 10.1016/0022-0000(88)90046-3; Buss–Krajíček PLMS 1994 DOI 10.1112/plms/s3-69.1.1.
