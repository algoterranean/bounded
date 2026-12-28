# E1300 — Actual physical original-source status propagation

E1292 identified a source-contract issue: the genuine positive
verifier checks the output from any completed source execution,
while an optional accepting-source interface requires distinguishing
an actual source YES output (possibly empty) from NO or timeout.
This cycle constructs the concrete native flag wrapper for arbitrary
legal two-work-tape search code, without changing its actual live rows.

## E1300.1 — Two extra states, one actual flag tick

For an arbitrary legal native search code H with q live states,
`flagged H` consists of the unchanged original H.rows, followed
by two actual blocks of 36 search rows. It has q+2 live states.
The old terminal labels q and q+1 become two live states; all original
live state destinations remain identical. The new first terminal is
q+2, and the original source YES state appends true, while the
original NO state appends false, taking one additional native tick.
Each appended tail row reads the actual two scanned work trits,
writes those same trits back, and moves no head.

Lean's `flagged_legal` checks all original and new rows, not an
abstract simulated instruction. `flagged_rule_old` proves the actual
rule selected on every original live native configuration is the
original rule. `flag_prefix` proves exact trajectory equality
through the original terminal, starting from the original actual
native origin. `flag_rule_terminal` proves exact new physical row
selection for both original terminal cases at all genuine scanned
trits. `flag_step_terminal` proves equality of complete configurations
with the original source configuration except for these two changes:

```text
state  := H.q + 2
output := original_output ++ [original_state == H.q]
```

Both work tapes, both work heads, and external input head are
unchanged, including in the NO branch. No generic simulator, newly
fabricated tape content, or assumed computational answer occurs.

## E1300.2 — Exact terminal time and source option at a finite cutoff

The checked `flag_first` gives the precise actual first-terminal
time t+1 of the flagged source whenever the original native source
first terminates at t strictly before the supplied physical horizon.
The original terminal itself is still a live state of the new
controller: all preceding configurations of the flagged wrapper are
proved live.

`decodeStatus` decodes only a *completed* tagged payload:
last bit true returns original raw prefix, false returns none.
Importantly, a live/timed-out flagged controller returns no tagged
word at all; using an arbitrary last bit of its partial physical
output is not authorized. The principal checked theorem is

```text
(sourceResult (flagged H) x (L+1)).bind decodeStatus
  = sourceResult H x L
```

for every legal H, every literal x and every natural horizon L,
including zero. Here `sourceResult` is the actual original
accepting-source option verified in E1292. This equality is both
sound and complete. It includes the boundary where H reaches its
terminal just at time L: the status bit is then physically emitted
at L+1 and is available. If H is still live at L, its original
terminal protocol is not complete by the new cutoff; even if it
terminates exactly at L+1, the flagged controller is still live and
no status tag is returned. An accepted empty assignment decodes to
some [], whereas a rejected empty output decodes to none.

This is an actual finite machine theorem, not the statement that
an arbitrary candidate answer can be supplied with one extra bit
of external advice.

## E1300.3 — Exact literal serialized code and resource boundary

`flagged_parse` proves the original native parser reads the exact
marked table of the flagged controller, and
`flagged_serialized_size` proves the marked code has length

```text
(q+2)+2+(q+2)*36*rowWidth(.search,q+2).
```

There are precisely q+2 live states and two extra blocks of 36
rows with one extra physical tick after the original source
termination. Although the original Row objects are unchanged, a
variable descriptor serializer must re-encode their destination
width using q+2; it cannot generally append new row bits to the
old already encoded body without adjusting widths.

The next useful source-compiler integration is a WRep variable
serializer from the old marked search code to this exact new
marked flagged code. The existing pinned
`PCMCodeTable.rows_rep/rows_exact` can decode the variable legal
source row list; `ControllerNormalizeTranslate1066.destBits`
and the row-relocation/variable-width emitters demonstrate actual
native rank-width padding and table enumeration. Their current
exact statements are specialized to their own decision/search
transforms and must not simply be cited as already compiling
`flagged H`. Construct the original-row identity destination
re-emitter in width q+2 and the 72 tail rows, preserving order;
then pass that source code through the existing native
normalization/positive compiler.

The physical status bit must also be preserved by the next
normalization/dispatch stage. In particular the earlier
`rawSource_value` drops a final bit and the existing
`DynamicPositive.code` verifies raw output without status guard.
Passing the flagged raw output directly as a SAT assignment would
incorrectly include its status bit in the assignment. Either
remove and test the flag from the true normalized output layout
before invoking `DynamicVerifier`, or use a status-aware
positive compiler. If the application needs only witness
genuineness rather than source acceptance provenance, the old
positive verifier already supplies the intended sound contract.

The original E1276 candidate generator and variable-code record
pipeline source draft remains not freshly replayed here. This
cycle is a new verified **physical source status transport**,
not an end-to-end variable WRep status-gated SAT compiler, and
does not establish a new PV1 independence theorem.

## E1300.4 — Replay

The new source is PhysicalSourceFlag.lean. It imports E1292's
CappedSourceResult (itself using E1284/E1276 and the original
PaperI/PaperIILoader modules). Fresh Lean 4.26.0 completed with no
errors, all ten printed principal axiom probes have no sorryAx,
and all ten concrete actual-native execution controls passed.
They include same original payload [true,true] with different
real source terminal states, both empty payload states, false-bit
payloads, both cutoff-at-old-terminal cases, ample horizon, and
binding decoded option to the genuine accepted word. The general
physical configuration proof applies to all legal native rows;
these finite controls are supplementary. Check lean.log and
dependency.log. No remote changes.
