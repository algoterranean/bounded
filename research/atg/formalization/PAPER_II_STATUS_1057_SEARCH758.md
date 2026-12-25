# Cycle 1057 – actual dynamic supplied-list validation and native frame counts

Eight new pinned Lean modules checked and frozen, no added axioms (PAPER_II_CYCLE1057_SHA256_SEARCH758.txt).

* ListNative: actual two-work native decision table scans length-delimited frame headers; A counts and erases payload extent, B counts completed frames; both origins explicit. At actual EOF, compare trailing true run with B+1. No guessed lengths or external parser result.
* ListScan: full native scan induction, exact arbitrary-word acceptance (including truncation, overrun and malformed tail), ordinary fixed degree three. Both tapes are actual, and every completed frame increments B exactly once.
* ListSemantics: recognizer exactly equivalent to original ConePack.decode w isSome. listOK_rep BRep for arbitrary list, not fixed arity.
* ListCountRun and ListCountSemantics: on accepted input the actual terminal B content is exact completed-frame count and head at origin. Count equals length of original decoded list, every possible accepted list.
* ListCountNative and ListCountFull: actual search mirror up to genuine first terminal then emit unary count by traversing exactly physical B tape, or marker-only if rejected. count_rep : WRep listLength, where listLength w is unary ((decode w).getD []).length, ordinary fixed degree. No guessed output or hidden trace data.
* ListDimensions: actual supplied unary expected dimension against decoded list length and grammar guard, independent of actual value. dimension_rep and dimension_exact reject malformed default-empty at dimension zero.

The list dimension checker applies directly to nested supplied clock rectangle and all ConePack lists. Native packed trace rows use a distinct flat codec; dynamic bit slicing and adjacency validation are not solved by the outer-list checker. Arbitrary list indexing/traversal, true accepted event filtering/counting, capped recurrence and native trace verification remain unfinished. Only 14/16 full PCM kernels remain discharged unless separately closed by other agents; permit and produce still open. No new PCM or independence claim.

Ninth module CertFront1057 also passed: shape_rep is an actual native BRep of literal four-field supplied certificate syntax, genuine unary time and positive degree, and actual nested clock rectangle row count d+1. shape_exact on original encodeCert demonstrates precisely these four predicates; no clock recurrence, row width, or trace validity implied. Nine modules total.
