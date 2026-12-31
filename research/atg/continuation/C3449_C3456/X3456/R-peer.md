# Independent R peer audit of ROOT3455

Independent re-elaboration from sealed source using pinned Lean 4.26.0,
-j1, recovered historical and unchanged checked prerequisite oleans,
and fresh /tmp/r-peer3455 output. No author source or object modified.
All 24 source/log entries and all 10 compiled-object entries in the
author's two manifests verify. Fresh controls.py output byte-identical
to original: 2268 append/wipe fixtures, 147636 physical transitions,
49896 actual payload bits, 2268 seals, 290304 exact rebound-cell
comparisons, first raw negative unit payload 000011100101001.

Mathematical scope:
* RebindQuery3455 proves pointwise equality of actual AppendV after
  sealing and CountV with merged length, using the supplied old/new
  payload bit equalities for U, and explicit support guard r≤mx.
  Proof partitions positions before query base, inside old payload,
  inside new payload, right delimiter, and beyond new delimiter.
  No independent existence of U or physical payment is inferred.
* RebindFrame3455 upgrades same-cell equality to literal frame
  equivalence in the same original W row, fixed state/input position,
  preserved work-head and output-length predicates. This is not
  a theorem that the next execution row exists or that the SAT solver
  accepts; it reuses the given physically encoded frame.
* ClearRead3455 uses PA discrete arithmetic to split arbitrary internal
  index i<k+a, obtains a difference index j<a, and proves both direct
  merged query cell and shifted backward read carry only a genuine
  binary symbol. ClearTape3455 additionally assumes the new right
  boundary is physically paid ≤T and a literal ClearFrame; occupied
  cells, markers and zero tail are actual word-position predicates.
  No unbounded tape-completion premise is hidden.
* ClauseWord3447 is the actual fixed 15-bit negative unit word via PA
  marked comprehension, bit 15 marker, six listed 1 positions.
  Fixed standard positions suffice for the finite constant payload;
  it does not assert arbitrary raw parser or solver correctness.
* Root source scope appropriate: no accumulated all-round history,
  no signed total solver, no PA independence result from these lemmas.

AppendSyntax3447 encodes cell range, data hit, marker, and pair predicates
in literal PA DFormula and proves direct physical frame equivalence.
AppendTail3447 only preserves actual metadata and proves paid beyond-
boundary zeros, not a transition schedule; ClearCells3455's explicit
scratch wipe similarly obtains zero tape0 and unchanged tape1 without
any claim of elapsed progress.

Final fresh replay: all ten source modules succeeded, all 30 principal
axiom prints independently reproduced and matched the author axiom
lines exactly, 0 axiom-free, no sorryAx. Order: RebindQuery 3,
RebindFrame 2, ClearRead 2, ClearTape 1, ClauseWord 2, AppendSyntax 7,
AppendTail 3, ClearCells 7, ClearDefs 0, ClearSyntax 3. Fresh object
output is isolated. Existing sealed dependency objects were permitted
as imports. Path-only linter warning in AppendSyntax does not affect
the theorem outputs. Independently rerun actual controls byte-identical.
No blockers or author changes.
