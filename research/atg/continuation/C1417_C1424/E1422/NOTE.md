# E1422 — Actual mode-to-unary-width cleanup and physical stored mode

## E1422.1. Real width reset and mode retention

`ModeCleanup.lean` is a genuine legal fixed four-live-state (144-row)
original native search source for either orientation and mode. Beginning
with a finite little-endian binary width word of length w on its actual
physical register, with the opposite marked one-cell work tape intact,
it scans the w binary cells in lockstep with the auxiliary head and
rewrites every nonblank data trit to unary 1. It rewinds using the
auxiliary's still unique origin marker; only **after** that rewind does
it advance the auxiliary head to cell1 and write mode as trit 1 (no
widen) or 2 (widen). It then restores that head to origin. Thus marking
mode true cannot confuse the preceding origin test. `run` proves exact
2w+4 ticks, both physical heads origin, full original unary-width tape
restored, auxiliary physical cells given by `aux mode`, external raw
cursor and arbitrary original output unchanged. `live` proves strict
pre-exit configurations are live; `aux_origin`/`aux_flag` certify the
actual marker and physical stored flag. Eight native cleanup controls
passed, both orientations and modes.

## E1422.2. Joined actual mode detection and cleanup

`ModeLive.lean` proves strict earlier-live prefix of the complete E1413
physical mode code: each pulse block, repeated raw-header scheduler,
three extra blocks, and original body-cursor rewind wrapper. All these
refer to actual native trace/state fields, not a mathematical model
of a distinct machine. This closes the exact condition needed to
redirect its old terminal labels.

`ModeCleanLink.lean` constructs a single fixed **26-live-state, 936-row**
actual original search table per orientation, combining the E1413
18-state body-cursor mode source with two four-state cleanup blocks.
Old mode YES/NO labels (no widen/widen) redirect to the corresponding
cleanup block's live entry; both then exit common real terminal26.
`run` proves for all legal q>0, capacity T>=width(q)+1, legal physical
width register at body cursor q+2 and arbitrary existing output, the
actual source ends after

    q+3 + ModeRun.elapsed(q) + 2*width(q)+4

transitions, with the original unary width **physically restored**,
mode bit exactly `widenPad(q)` stored on opposite tape cell1 (trit1 or
trit2), both origin markers and heads, raw body cursor q+2 and output
preserved. No runtime external mode choice or reset exists inside this
combined source. Eight full mode+cleanup controls pass, both orientations,
q=1,3,5,6 with both widening and non-widening cases. Combined endpoint
and elapsed are exact; a separately formulated strict-first-terminal
statement for the entire cleanup-linked wrapper is not supplied yet.

The E1397 complete actual true-origin width source yields exactly the
required ready physical configuration (width register and opposite one
cell, body cursor q+2, existing unary width output). **Remaining
junction:** those two complete stages are not yet one native true-origin
mode/width code. A physical orientation dispatcher reading second cell
of tape0 (q>0 implies width>=2 whereas opposite register length=1),
strict live proof for whole E1397 path, and exact block branch relocation
would join them. No claim that this junction has been executed is made.

## E1422.3. Conservative actual resource budget

`ResourceBudget.lean` proves w=width(q)<=q+1, T=q+2 suffices for the
separate physical width and mode/cleanup stages, final binary width w,
and scan/extra pulse bounds. `stageSum` sums the exact E1397 elapsed,
E1413 mode elapsed including rewind, and cleanup elapsed. It is bounded
by

    q*(2*w+4) + 17*q + 8*w + 41.

This is a conservative O(q log(q+1)) time and O(q) work-tape capacity
budget for these verified stages, not a bound claiming the still
unlinked orientation junction takes zero ticks. The actual mode stage
needs only w+1 cells per tape, and auxiliary mode true deliberately
uses trit2 at cell1, so future origin tests cannot treat aux trit2 alone
as unique until flag has been read or cleared. Remaining full serializer
work includes native second-cell orientation junction, old row width
w+12, q+2 header emission, 72 flag rows and marked framing. Width/mode
stage is not WRep or a general native interpreter. No object-theory or
independence conclusion is asserted.

## Replay

Cloud workspace was restored from private checkpoint; build directories
were absent. Fresh local reconstruction: E1333 clean Std-only base, 29
modules plus 23 later source modules in the exact import sequence in
`replay.sh`; all passed, dependency log retained. Four new modules
ModeCleanup, ResourceBudget, ModeLive and ModeCleanLink freshly checked.
Principal axiom probes ordinary Lean axioms only, no sorryAx or compiler
trust. Sixteen new actual native finite controls (eight cleanup, eight
full mode+cleanup). `replay.sh` reproduces exact source sequence into a
new empty build directory using pinned Lean 4.26.0; it was written from
the actual successful command sequence, not itself rerun into another
fresh directory. Source/log hashes retained. No Mathlib, commits,
remote changes or pushes.
