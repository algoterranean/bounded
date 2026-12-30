# E1397 — Fixed true-origin native raw descriptor to readable width register

## E1397.1. Strict actual prior live paths

E1389 left a physical orientation-dependent reader interface after the
cursor-halving endpoint. `CursorLive.lean` proves strict earlier-live
prefixes of the actual counted cycle, cursor cycle and whole original
raw-header cursor wrapper. The argument uses E1381 local counted step
transport, E1374 positive/negative pass live paths, actual cursor
projection and E1341 branch/suffix relocation. No transition follows a
terminal under the old local code. `ReaderLive.lean` proves all strict
pre-exit states of the actual oriented suffix reader, both over a
prefix/suffix format and its raw descriptor instantiation.

## E1397.2. Actual orientation discriminator and executable reader branch

`OrientationDispatch.lean` is a real legal two-live-state (72-row)
original native search table. Both heads initially origin, one work
register contains exactly one unary cell and the other is empty. It
moves physical tape 0 head right once, probes its cell 1, then rewinds
one step and exits after exactly two ticks. YES state 2 means physical
tape0 contains one unary cell (reader needs tape1); NO state 3 means
physical tape0 empty (reader needs tape0). Both full tapes and heads,
input cursor, and arbitrary existing output are preserved. Exact live
prefix and actual endpoint proven. `cursor_ready` and `reader_ready`
identify the physical configuration at the prior stage/next reader
entries, without claiming those identities alone execute a transition.

`DispatchReaderLink.lean` constructs the real fixed eight-live-state
(288-row) native table, concatenating the dispatcher plus both legal
three-state orientation-specific reader tables. Old dispatcher terminal
labels redirect to the correct live reader block; both reader YES
labels ultimately redirect to common real terminal 8. `prefix_iter`
proves generic exact original search prefix transport through the
redirected terminal using strict live condition and `Inv`.
`dispatch`, `readers_run`, and `run` prove the actual single linked
trajectory chooses the correct physical empty register and materializes
width, restoring the original body cursor. No meta-level orientation
selection, state reset, or recomputation needed at runtime. Bound and
output prefix assumptions appear explicitly in the generic reader link.

## E1397.3. Complete true-origin original-header to readable width stage

`HeaderReadableLink.lean` joins E1389's actual 21-live-state raw-header
cursor machine to the above eight-state dispatcher/reader. The resulting
fixed **29-live-state, 1044-row** original native search table is legal
and exact parser-certified. From actual `initial` on raw payload
`1^q 0 ++ D`, for capacity T>=q+2, the real trajectory now reaches
terminal 29 with:

* one physical origin-marked work tape containing exactly `width(q)`
  unary cells, the opposite containing exactly one unary cell;
* both work heads at true physical origin;
* unchanged original body cursor q+2 (no new external word);
* actual output `replicate (width q) true` inherited from E1381.

The final width-register orientation is the opposite of the active
counter orientation of the halving cycle, but that choice is made by
actual native tape inspection. The original input suffix D is arbitrary.
Exact elapsed is

    HeaderCursorLink.elapsed(q) + 2 + (2*(width(q)-1)+3)
      <= 16*q+24.

The whole linked path is one execution of one fixed legal original
native table from true origin. The final theorem asserts exact endpoint
and duration; strict pre-exit is proved separately for the previous
header/cursor and reader components, not yet as a separately stated
whole-machine first-terminal theorem.

## E1397.4. Remaining scope

The previous orientation junction is closed, and the original q is
converted all the way into a physically readable unary binary width,
not merely append-only output. The current output bytes are still
unary width, not a transformed descriptor; this code is a stage, not
already a flag serializer. Old row width is width(q)+12, and the
q+2 width-expansion mode, q+2 header emission, 72 new flag rows and
outer marked-code framing remain. The other work register is one-cell
rather than blank; next stage can use or clear it explicitly. A promising
mode test is comparing q+3 with 2^width(q), while preserving the readable
width on one tape (E1349 proved the arithmetic threshold); no new
physical q+2-mode theorem is asserted here. No WRep, EF, PV1 nonproof
or independence theorem follows from this native implementation alone.

## Replay

Lean 4.26.0 local E1357 fresh Std closure, E1374/E1381/E1389 replayed
modules. CursorLive, OrientationDispatch, ReaderLive and DispatchReaderLink
compiled freshly; HeaderReadableLink checked freshly. All principal
axiom probes in logs contain only ordinary Lean axioms (propext,
Classical.choice, Quot.sound as applicable), no sorryAx or compiler trust.
Seven actual full true-origin native regression controls passed for
q=0,1,2,3,7,8,31 (both orientation choices). Source/log hashes retained.
No Mathlib, commits, remote changes or pushes.
