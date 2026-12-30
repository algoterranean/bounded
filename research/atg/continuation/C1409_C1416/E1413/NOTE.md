# E1413 — Fixed actual q+3 pulse mode source from the original body cursor

## E1413.1. Arbitrary real pulse and strict live-prefix

`PulseLive.lean` extends E1405's verified physical ripple pulse from the
explicit leading-ones decomposition to arbitrary finite little-endian
Boolean words. `carryLen`, `next`, `wraps` are the exact abstract word
steps. `pulse` proves on the actual oriented native code, with capacity
T>=word.length+1, the full endpoint after precisely 2*carryLen+3 ticks:
updated physical word and actual YES fit/NO wrap terminal. `live`/
`pulse_live` prove all strict earlier configurations live. `next_length`,
`next_value`, and `wraps_exact` establish fixed physical width and exact
value/overflow of the word. No input cursor or output changes in a pulse.

## E1413.2. One fixed actual repeated pulse and extra-pulse controller

`RawPulseDriver.lean` constructs a genuine 17-live-state (612-row)
original native search table for each of the two register orientations.
State0 is a raw-input scheduler. On a true header bit, it advances input
one cell and enters a shifted physical pulse block; pulse fit returns
to scheduler0. On the false delimiter it advances input to the raw
body cursor and enters the first of three fixed extra-pulse blocks.
Each extra pulse fit continues to the next, final fit terminates YES
state17, and any wrap terminates NO state18. This early stop is sufficient
for the persistent overflow bit; the later raw body is not read. The
actual table's legality is proved symbolically from original pulse row
legality and finite scheduler row cases (no native-decide trust in
principal theorems). `row_reloc`, `step_reloc`, and `iter_reloc` establish
literal actual row selection and native trajectory through redirected
terminal transitions. `pulse_block`, `sched_true`, `sched_false` give
the concrete source continuation interfaces.

`ModeRun.lean` proves exact mathematical and actual native recursive
scheduling. Starting from w=width(q) zero bits, the q header pulses all
fit: q<2^w. `scan` proves an arbitrary no-wrap prefix of the single
repeating physical source table, `raw` consumes exactly q true bits and
false delimiter and reaches the first extra-pulse entry with value q.
`extra_run` proves the actual remaining three pulse blocks or earlier
wrap exit. `extra_mode_exact` proves early wrap occurs iff
2^w<=value(initial word)+number of available pulses. Thus `mode` and
`run` prove, for every q>0, exact native terminal label18 iff
`widenPad(q)` (equivalent to 2^width(q)<=q+3), else native terminal17.
This is an actual fixed native code, not a meta-level interpretation of
repeated pulses. Exact elapsed is the sum of the individual pulse costs
and scheduler ticks, with input cursor q+2, both heads zero, output
unchanged, and exact physical final binary word specified. No claim that
the counter bits are already reset to unary all-ones on a non-widen exit.

## E1413.3. Real body-cursor rewind and mode source link

`RawRewind.lean` defines a legal one-live-state, 36-row actual source
which holds both work tapes/heads/output, moves native input head left
until the unique input symbol0 (physical origin), then moves right once
and terminates. `run` and `live` prove exact h+1 ticks and strict live
prefix for arbitrary legal h, endpoints at input head1. It links via
proved actual branch transport to RawPulseDriver. The resulting fixed
18-live-state (648-row) original native mode source per orientation
runs from the E1397 body cursor q+2 with existing readable old width
register (zero binary word) and arbitrary existing output. `joined_run`
proves one actual physical execution for every positive q and sufficient
capacity T>=width(q)+1. After the actual rewind and q+3-or-earlier-wrap
pulse sequence, input cursor is restored to the exact original body q+2,
both work heads zero, original output preserved, physical width length
preserved (binary contents specified). Common terminal18 means no
widening and terminal19 means widening. This final result does NOT rely
on an external actor resetting the cursor. Ten actual complete mode
controls passed, both orientations, q=1,2,3,5,6, including both widening
and non-widening boundary cases.

## E1413.4. Scope and next work

Actual mode detection from the existing E1397 physical width/body-cursor
interface is now closed for the given orientation. Next link that stage
into the complete true-origin source by preserving or physically
rediscovering which tape holds width; if both physical registers have
length1 at q=0, note legal old descriptors require q>0 and then width>=2.
For mode source, prove full strict earlier-live paths (individual pulse,
raw rewind already checked) if using branch-link redirection. Recover
unary width after non-widen mode by physical scan replacing all nonblank
bit trits by 1; the widening early-stop word has wrapped to zero, but an
explicit cleanup is harmless and allows uniform stage. Preserve mode
through actual finite-state continuation/local tape flag, add 12 fixed
action bits to width, emit q+2 header and append 72 flag rows with outer
framing. No full variable serializer/WRep or PV1 nonproof/independence
result is claimed from these component theorems.

## Replay

Lean 4.26.0 using E1357 fresh Std-only closure, E1405 BinaryPulse and
PulseArithmetic freshly built. PulseLive, RawPulseDriver, ModeRun
compiled; RawRewind checked. Principal probes in logs show only ordinary
Lean axioms, no sorryAx or compiler-trust axioms. Ten actual full
joined-mode native controls and all specified exact source theorems
passed. Source/log hashes retained. No Mathlib, commits, remote changes
or pushes.
