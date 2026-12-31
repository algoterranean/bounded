# Final actual same-horizon search-history uniqueness

SearchEqFormula3411 (2) defines actual old-language row equality between
the two real represented history strings V,W, over state/input, both
head and both cell lanes, output length and every payload bit, and proves
its exact literal expanded PA DFormula translation, guarded by i≤T.

SearchTraceUnique3411 (3) proves initial row field equality from the
original dynInitial conditions and actual sShape (length0 and zero
tail imply all output payload bits zero), derives RankLocal for both
histories from the actual static search checker, and applies literal
expanded_induction to that concrete guarded equality formula. The
checked local searchStepUnique3411 is its successor. Consequently any
two complete genuine SearchPrefix3399 at the same q,b,n,T and same
e,F have SearchSame3404 at **every internal row i≤T**, with no separate
rank/initial/determinism assumptions. All observable row-state,
input/head/work cells, output length and payload agree. This includes
terminal freeze. This theorem is fieldwise same-horizon equality,
not an additional cross-horizon/crop theorem, raw non-field
bit extensionality theorem, wrapper semantics or time bound.

Additional native controls: 64 pairs of independently initialized
actual marked code history grids (different random suffix defaults),
412 successor comparisons and 166,135 equal prefix bits. Full grids
agree on those finite fixtures after all rows filled.

Eight separate step checks plus two equality syntax/guard checks and
three final uniqueness checks total 13 new late audits, all standard
Lean axioms only, zero free, no sorryAx. With the earlier 11 transport
checks Z3411 has 24 fresh author-verified principal checks. Replay the
original replay.sh into a temporary object directory or use verified
objects, then replay SearchUniqueFields3411, SearchUniqueOut3411,
SearchStepUnique3411, SearchEqFormula3411, SearchTraceUnique3411 in
that order and run unique-controls.py. Exact source/log hashes and
separate verified object hashes. No push.
