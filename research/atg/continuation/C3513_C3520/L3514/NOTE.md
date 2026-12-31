# L3514 — Measured-width, unused cells, and exhaustive status

Benign mathematical finite transition system in arbitrary models of PA. All all-model proofs refer to the literal historical trace semantics and require a genuine supplied `PrefixGood3253` paid history, sufficient horizon and explicit finite transition row certificates. No global history is asserted by these local results.

## Checked mechanisms

* `WidthRow3514`, `WidthSyntax3514`, `WidthSegment3514`: if the actual selected row of a finite machine echoes the width tape and keeps its cursor, literal PA induction transports both arbitrary internal cursor and every width cell over a paid segment. The actual `Measured3394` unary width is preserved independently of cursor position if all cells echo. `carryWidthStable3514` proves the required selected-row conditions from actual `carryAll3506` for each internal prefix of the carry, rather than assuming future frames.
* `TailRow3514`, `TailSyntax3514`, `TailSegment3514`: a genuine live row cannot change an unselected candidate cell. Literal PA induction transports every cell strictly above an actual candidate-head envelope, including blank-tail cells. `carryBlank3514` supplies that envelope throughout the real internal carry prefix from its already checked actual state recurrence.
* `StatusFlag3514`: actual state28 (both width and candidate right sentinels) sets tape0 flag1 and does not move its head, while entering state5. `StatusNo3514`: in state5, flag1 on the selected tape0 head forces the literal global NO terminal state (q+1) using exact row semantics, independent of other scans.
* `RightWidth3514`: actual state27 echo scan keeps width tape and its cursor unchanged during arbitrary internal forward traversal; the literal rightward state induction supplies each intermediate selected-row proof.
* `TestClosure3514`: finite-list state set has literal PA syntax; finite table destination certificates plus absence of exit states give actual state membership throughout an arbitrarily long internal interval. Explicit no-exit premise, not assumed later test-state membership.
* `TestWidth3514`: actual first-exit state-set closure supplies the selected-row proof at every earlier represented row. With actual finite-table row certificates for that state set, width tape and its cursor are preserved through the whole pre-exit interval including the exiting transition. No future width frame or test-state membership supplied.
* `FullExhaust3514.fullExhaust3514`: from the actual last rejected all-one word of width n, with measured-width tape and its cursor at n, **global NO at exactly n+3 physical transitions**. Literal arbitrary-length carry, preserved measured-width tape, actual overflow marker, physical flag1 and no-terminal row all compose. An actual first-record/exhaustive absence proof still depends on proving all earlier ordinals were tested.

## Mathematical controls

All 176,904 actual finite transition rows over 177 historical test states plus carry/forward/width/newmarker/status states: state closure and width/record mutation (the actual seal writes a sentinel at its selected head; this is not unconditional echo at arbitrary inconsistent scans), flag write and flag-controlled global NO. An actual full single-candidate test was run on 500 inputs (77 YES), with width tape/head and candidate tape preserved over 28,506 rows. The actual full bounded-stage controller, including initialization, test/carry, width growth and final status, was then tested on every binary raw string of length <=6: 127 cases, 1 YES, 126 NO, 10,795 checked candidates, 1,420,579 physical rows. Each standard candidate ordinal equals the marked word and never skips; final positive witness is least, exhausted negative checks every ordinal. These are finite controls, not an all-model theorem.

## Remaining scope

No full ordinary solver theorem or independence claim. Complete the actual test execution in arbitrary PA models from the initial reserved cap using first-exit bounds, no missing grammar branches, physical cap increments, global literal candidate roster, minimal witness and status, and nonstandard input construction. In particular the same-width physical increment theorem L3506 is separate from the global verification that the controller has checked every preceding ordinal. New actual width growth still needs all invariant transports and the physical cap as a single recurrence at full test boundaries.

No commit/push.

Replay from repo root: `bash research/atg/continuation/C3513_C3520/L3514/replay.sh WidthRow3514 WidthSyntax3514 WidthSegment3514 TailRow3514 TailSyntax3514 TailSegment3514 StatusFlag3514 StatusNo3514 RightWidth3514 TestClosure3514 FullExhaust3514 TestWidth3514` and `python research/atg/continuation/C3513_C3520/L3514/controls.py`.
