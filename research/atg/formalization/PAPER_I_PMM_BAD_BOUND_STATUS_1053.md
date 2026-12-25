# Paper I Rev941 — actual BIP bad-event bound and local nonbad progression, Cycle 1053

**13 restored/new exact original-import Lean modules, 105 audited theorem declarations, all passed on pinned Lean 4.26.0 + official Mathlib.** The previous diagnostic drafts were promoted only after exact old-source dependency DAG replay. No draft or reduced-import diagnostic olean used in this result.

## Canonical U-run lower encoding

- `PaperIPMMRunData` (8): actual quotient-run edge intervals→contiguous vertex intervals (`runData`), same-layer vertex injection and occurrence for every class.
- `PaperIPMMRunEncoding` (11): exact dependent edge-index fiber bijection, actual U.card edge mass and U.card+p vertex mass, true separated graph encoding containing U and separating its real reference runs. Exact ≥1/(2N^|U|) fraction.
- `PaperIPMMFreeRelabel` (7): genuine free graph bijection, literal edge presence and actual vertex frame/path-label transport through the restriction's fixed per-layer bijections.
- `PaperIPMMFreeEncoding` (6): actual original restriction completion lower fiber, with physical selected U edge presence and separation of true original partial runs. `actual_local_lower_fraction`: l!^k ≤ 2*l^|U| * |LocalEncodings|.
- `PaperIPMMRunOwner` (1): actual selected-term owner is constant across unknown edges on a true run, from reference BIP independence. Induction on unknown edge layer gap, not an assumed independence of every encoding graph.

## Full actual simultaneous bad-event count

- `PaperIPMMBadData` (12): actual normalized selected-term witness with finite reference completion H, per-child no-contained-term nontriviality, explicit retained T and independent selected terms. Shrink T to T' by intersection with true selected term union, which preserves independence on selected unknown edges; T' and genuine free U both have ≤rs real edges. Fixed matching edges are identical in every completion. Every local encoding contains all selected edges.
- `PaperIPMMBadLower` (3): `encodedWitness` constructs the actual decoder certificate in every genuine separated LocalEncoding. The selected unknown tags separate by reference run owner. Full local lower fiber and decoder upper bound instantiated. `simultaneous_bad_bound` is unconditional finite counting for this genuine Bad event:

  |Bad| * choose(N,l) ≤ |Restriction| * (2*l^(r*s)) * (J*r)^s * (s*k+1)^(r*s) * choose(N-s,l-s),

  under l>0, 2(rs)^2≤l. The exact cardinal measure is previous-cycle uniform restriction incidence. The coarser optional-slot advice estimate is explicitly polynomial in k for fixed r,s. BadData requires per-child no already-contained term, weaker than semantic unresolved and therefore safely larger; semantic unresolved implies this needed property. No hypothetical lower-bound premise is used. This closes the finite bad-event encoding/counting portion of the switching lemma.

## Exact local nonbad progression

- `PaperIPMMPartialExtension` (7): true graph completion iff no same-layer source/destination collision; joint incompatibility of separately consistent sets gives actual cross collision between unknown edges.
- `PaperIPMMKnownBoundary` (19): known partial connected vertices, exact low/high endpoints, exposed forward/backward boundary of unknown actual edge and agreement on connected vertices.
- `PaperIPMMKnownTransfer` (9): connectivity and exact physical boundary queries invariant in every actual completion of known edges. Queries can be computed from any reference full completion, without knowledge of answers in the actual graph.
- `PaperIPMMQueryProgress` (10): stage query set at most four per selected edge, selected unknowns hit, cross-collision and linked unknown edges hit, actual graph answers present, consistent candidate containing hit edge necessarily contains that revealed actual edge.
- `PaperIPMMStageProgress` (8): entire stage query set reference invariant; actual selected, jointly incompatible, and linked unknown cases all acquire a genuine newly revealed edge in any compatible surviving candidate.
- `PaperIPMMStageDecrease` (4): these actual cases imply strict decrease in unknown-edge count, exact unknownCount=0 iff candidate contained; still requires maximal selection to supply the alternative.

## Remaining proof obligations

1. Formal finite maximal jointly consistent independent selected-term collection on each transcript, candidate selection from unresolved children only; prove its size<s under nonbadness (fixed restriction and retained T), and that every unresolved candidate with a remaining unknown edge satisfies one of the exact three StageAlternative cases. All local progress, actual consistency, and reference-query invariance components now checked. Build common adaptive decision tree through at most r stages, each at most 4rs queries, with all output vectors correct after stages. Do not assert this theorem yet.
2. Formal binomial-ratio bound, gate-level union and finite depth/scale induction for fixed-depth polynomial-size circuits with arbitrary subpower fan-in, ending at the already checked actual endpoint height contradiction. Then actual named-program uniform finite omission (compiled actual program portfolio and native source from Cycles1048–1049).
3. Hard-seed appointment and literal finite lower sentence internal transfer still conditional in separate modules. This cycle closes neither full PMM switching theorem nor joint independence.

See `PAPER_I_PMM_BAD_BOUND_AXIOMS_1053.txt` for all 105 #print axioms. Exact #print axiom logs contain only standard Lean axioms, no sorry. Remaining proof work is now a discrete finite tree/maximality wrapper, not an unproved switching probability encoding estimate.
