# C1087 — exact standard typed LOC serialization into C1085 source interface

**Owner PASS:** seven new Lean modules, 54 proved theorem declarations. All final sources compile on pinned Lean 4.26.0. No preexisting source changed. This closes the specific C1086 review gap concerning standard semantics of the *same* literal independent N/C source representation, not merely the earlier separate finite compiler.

## Actual typed source construction

For each typed acyclic Program n k, chart is wire 0, state input j is j+1, gate i is n+1+i, and the fresh reserved zero wire is n+k+1. Old gate rows are the original actual typed Program sourceRows, including input guards. The actual binary row normalization translates each original gate and adds one zero self-XOR pin. Thus sourceR(n,k)=sourceM(n,k)=n+k+1 (maximum wire index and number of rows respectively). A genuinely generated dense Boolean list encodes each of the three one-hot operand/target arrays, and a generated tag list encodes AND/XOR rows. Canonical trimming preserves each bit. No description is supplied by an oracle.

Every accepted standard GateWitness on precisely these generated tables is the actual typed evaluator for the state input recovered at positions j+1. Conversely, for every ordinary input x an actual marker-safe vector string is generated, accepted, and recovers x. Every accepted source witness is uniquely the canonical generated valuation for its own input (including the fresh zero bit); this uniqueness does not imply uniqueness of the final sparsely padded target.

Nout and Cout are likewise actual bounded lists encoded one-hot. Nout has n+1 rows: row 0 selects chart wire 0, row j+1 selects the original typed next-output wire. Cout has w rows selecting original typed cost outputs. Selectors satisfy exact C1085 premises, with no assumed output evaluation identities. From arbitrary accepted source witnesses we prove selected cost bits are exactly the typed evaluator's ordinary cost list for its recovered input. Current links iff the same state input, and candidate links iff L.next of the N witness's state input. The existing low-to-high strict lexical relation is related to these actual cost bits and ordinary unsigned cost comparison.

### Headlines

- typed_certificate_optimal: for every finite typed LOC L and designated input x, the actual C1085 original-source certificate relation with recovered N input x is equivalent to ordinary L.optimal x, using the explicit generated independent N/C descriptor and selector strings.
- original_typed_totality_iff: actual OriginalLocalOpt on the generated independent source descriptors iff there exists an ordinary optimum.
- typed_original_totality: the original generated typed family is standard true for every L, via ordinary finite minimum.
- typed_sparse_target: directly instantiates the exact C1085 internal_original_loc_sparse on these same canonical literal generated source descriptors, obtaining actual sparse rank target data in the standard model, with recognizable literal sparse promise and feasibility iff ordinary optimum existence; its feasibility holds unconditionally for every typed finite L.
- typed_certificate_unique: for a designated recovered input the original A,B,C witnesses of the generated descriptors are exactly the canonical evaluator strings for x,x,L.next x, respectively. The final padded rank target is not asserted unique.
- typed_dimensions_exact, typed_source_size, typed_rank_witness_size: exact declared target arithmetic and explicit polynomial standard source and accepted rank-witness bit bounds.

The canonical standard source descriptor footprint is O((n+k)^2+(n+l)^2+n(n+k)+w(n+l)), by actual list lengths. With R=2n+k+l+3, Lrows=2n+k+l+2, d=3(R+1)+4w+1, q=3Lrows+2(n+1)+4w+4, target dimension is (q+1)d and rows q(1+d). Accepted rank witness length ≤((q+1)d)^2+1. These are polynomial in typed source sizes, with no hidden compressed numerical dimension. The literal compiler's actual emitted coefficient-word length is governed by C1082's explicit formula.

## Modules and proof counts

TypedTable1087 (13): actual finite table/bit/tag serialization, bounds and exact descriptor relations.
TypedCircuit1087 (12): actual row compiler, standard source valuation construction and arbitrary witness evaluation.
TypedSelectors1087 (12): actual selected next/cost one-hot strings, chart and boundedness, exact selected cost semantics.
TypedLOC1087 (5): current/candidate links, exact typed certificate iff and standard totality.
TypedSparse1087 (6): direct C1085 target instantiation, standard truth and exact arithmetic.
TypedUnique1087 (4): exhaustive coordinate coverage, spare zero, canonical witness uniqueness and triple uniqueness.
TypedSize1087 (2): actual polynomial stored source and accepted rank witness size.

## Scope

This is an exact ordinary finite serialization into the *actual* C1085 original-source relation and then literal sparse rank instance in standard canonical model; the prior ha/hb evaluator-identification premises are discharged by actual generated descriptors. It does not by itself prove nonstandard typed circuit evaluation/totality or a closed bounded-arithmetic source totality sentence, nor a PV₁/TV⁰/T₂¹ proof-theoretic witnessing theorem. An executable bound on the entire model compiler's bit runtime is distinct from these exact finite descriptor and witness sizes. No unconditional independence claim. The original-source uniqueness theorem is not final padded rank point uniqueness. A closed standard-true typed source family and its endpoint witnessing/countermodel bridge can now use this theorem instead of an assumed standard serialization premise.

Audit: 54 named theorem axiom prints; source SHA manifest verifies final files. Owner cache /tmp/balanced1087.
