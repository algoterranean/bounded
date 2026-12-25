# C1084: literal internal N/C composition

**Owner verification:** ten new Lean modules, 45 named proved theorems, pinned Lean 4.26.0. No preexisting source changed. All ten compiled from their final source. The exact module dependency sidecar checks the 45 theorem declarations.

## Main progress

We now build three actual disjoint circuit copies inside every bare V0 model, using ordinary bounded comprehension on two supplied well-formed AND/XOR descriptor strings padded to a common maximum coordinate r and row count m. Block zero contains N; blocks one and two contain C. Row addresses are j*m+k and coordinate addresses are j*(r+1)+a. The resulting dimension 3*(r+1), row count 3*m, and every row/address are covered by the proved bounded quotient/remainder and uniqueness lemmas. This is an actual uniform source descriptor construction, not a supplied allocator.

Next append 2*(e+1) exact XOR links. For current C, input coordinate i≤e is equated with N's current input i by a row A⊕B=z. For candidate C, the corresponding input is equated with the N output v read from the actual one-hot output selector table (i,v), again using A⊕B=z. The subsequent pin compiler forces z=false. We prove the emitted rows are legal, all are covered, and their exact witness meaning is those equalities, not an approximate simulation. Each of the three source valuation strings can also be projected from a combined assignment by actual bounded comprehension, with its marker and chart when the block chart is true.

The headline theorem `internal_compose_pinned_sparse` constructs all of these descriptor strings, pin rows and the sparse rank target, and proves exact model-level equivalence to a combined N/C/C gate witness with both links, zero pin and requested true output. It holds in arbitrary bare V0 models. Inputs include the original two actual gate descriptors and one-hot N output map, which has its own literal bounded well-formedness syntax; no hidden witness generator.

## Modules

- Block1084 (7): literal three-copy gate table compiler; actual bound, dimension and row coverage.
- BlockExact1084 (6): exact operand and tag table semantics, legal source and uniform construction.
- Glue1084 (5): actual link-table construction by old bounded comprehension and coverage for two link blocks.
- GlueExact1084 (7): exact all-old/new-row bit and tag semantics and bounds.
- GlueWF1084 (6): one-hot uniqueness of actual emitted links, including current and candidate rows; uniform gate-WF extension.
- GlueSem1084 (3): old equations preserved and link equations equivalent to literal current and candidate input matches when z=false.
- BlockSem1084 (2): exact three-block witness semantics.
- CircuitCompose1084 (5): combined actual descriptor→pinned sparse rank compiler with both link families and exact source witness equivalence.
- SourceFormula1084 (2): literal bounded well-formedness for N output map, and equivalence of two original well-formed input formula assumptions to the 3-block source requirement.
- BlockExtract1084 (2): actual marker-preserving bounded-comprehension projection of source assignment and genuine per-block gate witness.

## What is not yet complete

The two source descriptors have a common padding convention (construction of arbitrary size normalization remains future work). To identify the circuit witness with the full standard-true LOC family in a nonstandard model, the actual cost-output selector and comparator/mux normalization tail still must be internally appended and their precise local optimality condition proved. The present output pin t is a designated preexisting wire, not implicitly a cost comparison. This cycle does **not** show generic pinned circuits always feasible, nor any unconditional independence, nor a proof-theoretic PLS completeness theorem. C1080/C1083 establish finite ordinary LOC correctness/feasibility, and C1084 now closes its substantial internal source composition part. The next essential task is actual unsigned-cost comparison using output maps and a chart/zero pin, followed by literal local-optimum decode. No arbitrary geometry embellishments needed.
