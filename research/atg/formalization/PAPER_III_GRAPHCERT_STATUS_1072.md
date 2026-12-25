# Rev941 graphind(3): actual König equality, owner verified C1072
This adds the literal supplied matching/ordered vertex-cover equality statement. Actual matching domain is supplied as increasing left-label list, actual adjacency matching bit matrix checks saturation precisely on that list and row/column uniqueness, cover is supplied as increasing interleaved vertex-label list. Both have same length k. Every actual cover in the residue graph has length ≥ target; every supplied partial matching has length ≤ target; equality therefore implies actual left-saturating matching, yielding a missing full MOD(q) row array. The standard truth has its own finite constructive proof: maximum deficiency, Hall matching with added dummy-right vertices, selection of exact real matched domain, actual finite bit-matrix pack and ordered domain/cover pack. This is not an external assumed König hypothesis.

Actual same p-subpower hull now falsifies five literal standard-true sentences: directed/undirected pathcut, Hall implication/alternative, König equality. Exact two-sided König independence for every covered p full subpower theory, anchored proper rational union/stages, bare proper stages and V0. No claim for arbitrary intermediate theories or endpoint TV0/PV1.

Nine source modules (35 distinct printed named proofs, owner clean), separate independent replay requested:
- KonigLists4: actual ordered deletion/equal-cardinality membership reverse, full ordered identity list.
- KonigCover8: interleaved tags and their bounds/disjointness/order, actual internal endpoint-choice ordered list.
- KonigLower3: maximum covered right label and genuine cover lower bound in arbitrary V0, forced bigger successor contradiction.
- KonigMatching3: partial matching domain bound/exhaustion, equality certificate implies omitted full residue.
- KonigSyntax3: exact literal bounded cover/partial syntax and full equality sentence semantics.
- KonigCountermodel3: same actual five-sentence joint hull, exact positive nonproof.
- KonigFinite1: exact finite deficiency with Mathlib Hall's checked theorem and added dummy-right labels, real witness cardinality.
- KonigStandard3: actual standard canonical physical relation/ordered-list witnesses, literal standard truth.
- KonigIndependence7: exact literal two-sided proof transfers.

Clause(4) flow/min-cut/augment-or-cut is separate and still needs exact supplied row/column counts, actual positive-flow support extraction, standard max-flow certificate and bounded transfer. No broader graph proposition claim yet.
b0d1515e7f8abff4129d69a523f8866d3036c0db5d9b6181330514230683a6cf  research/atg/formalization/PaperIIIGraphKonigLists.lean
a80106493010c59306a7a9389a87d839171b5e16e64ba8d527c4a990743f4a64  research/atg/formalization/PaperIIIGraphKonigCover.lean
7783eab94a31de9c11fbf166c818884447113811c016ccc2d7969d246c2b8ee6  research/atg/formalization/PaperIIIGraphKonigLower.lean
59ccca067e3446c077487b3f6d8febc04dc6b0b35c849e2aeabf984bf6a56df4  research/atg/formalization/PaperIIIGraphKonigMatching.lean
ad4683aec5af3db72dd0f231a8b027bc50c0c8be8ea4100c9c8300ad98412353  research/atg/formalization/PaperIIIGraphKonigSyntax.lean
a68a427211741fb3ef2105df594dab47879998b02849afa7e76cb7b643169f50  research/atg/formalization/PaperIIIGraphKonigCountermodel.lean
c175dec6a0ff811e1ea8a86927e6bcabae2b1b11fa2955581ebbeefd97ef9f46  research/atg/formalization/PaperIIIGraphKonigFinite.lean
65f355c9c36e9a24bf172d251feddf47538c49b8f0de9b44b250fd4538fcbb9f  research/atg/formalization/PaperIIIGraphKonigStandard.lean
5c8426f2e09e82a89deb9918e0fdb3614393fbc9e9f2bb6420fa4e6c4fb05a87  research/atg/formalization/PaperIIIGraphKonigIndependence.lean

### Flow starter, separate owner PASS
PaperIIIGraphFlowCounts (3): literal bounded invariant for actual supplied prefix CountRows, exact endpoint count zero iff no selected bit; positive iff actual selected bit exists. Valid in arbitrary V0 models, not standard cardinality alone. Helps derive positive flow support from actual row/column counts. Not full flow statement. Total cycle: ten modules, 38 distinct checked theorem declarations.
2b947fe7e0e9884bbda487ff2d483ca71e45530e2501fc07f35a22c31889ef00  research/atg/formalization/PaperIIIGraphFlowCounts.lean
