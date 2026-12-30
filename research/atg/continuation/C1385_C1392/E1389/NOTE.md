# E1389 — Reversible physical cursor staging of actual width into a readable counter

## E1389.1. Use the existing raw header as an input-side unary ruler

The E1381 counted cyclic machine emits unary width to append-only output.
Instead of treating this output as readable or adding a third work tape,
`CursorCycle.lean` physically moves the existing input cursor one step
left on each output-bit action. All 648 actual table rows preserve their
original destination, output append, work writes and work-head movements;
only input movement field 2 changes (hold otherwise). This is legal and
parser-certified. `neutral_checked` verifies by **kernel decide** that
all 648 rows of the original counted cycle are input-symbol neutral for
fixed state and two work symbols. `neutral_actual` proves the actual
native lookup is consequently independent of the changed input cursor;
`rule_map`, `apply_map`, `step_map`, and `iter_map` prove the exact physical
projection for an arbitrary baseline native valid configuration: same
state, both physical tapes and heads, and output, but actual input head
`baseline.inputHead - baseline.output.length`. The subtraction correctly
saturates at zero; the specific raw-header use never needs to cross the
origin. The original counted table is also kernel-checked to have only
hold-input actions and append actions 0 or 2.

## E1389.2. True raw header => staged cursor

`HeaderCursorLink.lean` connects the original E1357 physical header
loader to the changed counted cyclic table. It derives the suffix
readiness invariant from the actual original initial configuration and
header trajectory, not an external preloading assumption. On raw input
`1^q 0 ++ D`, at capacity T>=q+2, the real fixed 21-live-state native
machine reaches exactly the same endpoint as E1381, but cursor is now

    q+2-width(q), where width(q)=floor(log2(q+1))+1.

The output remains `replicate (width q) true`. One origin-marked work
register is empty and the opposite holds one unary cell. The actual
elapsed time is unchanged, <=14q+19. The exact original body cursor is
recoverable from the existing raw header; no output readback, changed
input word, or additional tape is assumed. Four true-origin actual
native controls pass.

## E1389.3. Actual reader materializes width in an empty work register

`SuffixReader.lean` defines a legal 3-live-state native source table for
either physical orientation. Start from the staged input cursor on the
original raw header, with a physically empty origin-marked register and
one unary cell on the other tape. The state-0 tick moves the empty work
head right without moving input. Each remaining raw true bit writes one
work 1 and advances both cursors. The raw false delimiter writes one
additional work 1, advances input to the body, and starts rewind. The
reader restores the new count register's head to its true origin and
preserves the other physical register and arbitrary existing output.
`run` proves this for arbitrary prefix P and suffix D around `1^m0`.
`width_le`, `width_pos` and the exact original payload decomposition
prove `raw_run`, with no additional header supplied from outside:

* starting cursor `q+2-width(q)`, exact duration `2*(width(q)-1)+3`,
* empty selected work register becomes the actual physical unary
  `width(q)` register, other register retains its one unary cell;
* both work heads at origin, original raw body cursor restored exactly
  to q+2, existing output unchanged.

`ready_from_cursor` gives the literal equality between the prior staged
cycle endpoint (with state reset to reader entry) and the proper reader
start configuration; the reader selects the **opposite** orientation to
the active counter left by the cyclic stage. Eight actual reader controls
pass including both orientations, q=0,1,7,31. The state reset here is
an interface equality, not an asserted executable dispatch. A single
fixed combined table still needs an orientation-aware live continuation
(dispatch using physical work cell 1 status, or preserve orientation
on final state); the two separately verified reader tables require the
matching orientation. No claim of one linked no-reset whole machine for
this last two-stage junction is made.

## E1389.4. Scope

We have a genuinely readable width counter materialization method on
unchanged actual raw header; the source cursor acts as the physical ruler,
then the reader writes work cells directly. Next close the fixed native
orientation dispatch/junction, convert width to row width (12 fixed
action bits), compute q+2 mode and emit q+2 descriptor header, flagged
row tail and outer framing. The final opposite register contains one
unary cell, not blank. No full WRep variable compiler, general native
interpreter, object-theory bridge or independence claim follows.

## Replay

Lean 4.26.0 with E1357 Std-only closure plus already fresh E1374/E1381
modules. CursorCycle and HeaderCursorLink compiled freshly; SuffixReader
checked freshly. All principal axiom probes in the three logs contain
ordinary Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`),
no sorryAx or compiler-trust axiom. Fixed finite table neutrality,
legality and original action classification use kernel `decide`.
Twelve actual native regression controls passed; source/log hashes
retained. No Mathlib, commits, remote changes or pushes.
