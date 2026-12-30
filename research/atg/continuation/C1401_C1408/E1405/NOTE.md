# E1405 — Actual readable-width binary counter pulse and exact q+3 overflow criterion

## E1405.1. Use the existing readable width register as w binary digits

The E1397 endpoint has one origin-marked work register w=width(q) unary
cells and the opposite marked register with exactly one unary cell.
Instead of building a potentially 2^w-length unary counter, encode
binary zero by work trit 1 and binary one by trit 2; the width register's
existing all-one unary physical contents are already the w-digit zero
representation. The opposite register acts as the true-origin reference
since its only trit2 is at the origin, and both work heads move in
lockstep. Thus binary-one trit2 in the data register does not confuse
the rewind condition. No third work tape, external reinitialization, or
append-output readback is needed for each physical pulse.

`BinaryPulse.lean` gives a genuine orientation-dependent four-live-state
(144-row each) original native search table. State0 advances both work
heads into the first binary digit. State1 clears each leading one
(trit2->1), advancing both heads. On first zero (trit1) it writes one
(trit2), and on blank width sentinel it preserves blank. These direct
tape cases enter different rewind states, and use the other tape's
origin marker to restore both heads. Actual terminal YES state4 means
increment fit; NO state5 means overflow. `run` proves the exact full
physical endpoint after 2k+3 actual transitions for k low one trits and
then zero or sentinel, including all cells, both heads at origin, and
arbitrary input cursor/output unchanged. Source data is deliberately
modified as a binary counter; its width, not the original unary-zero
contents, is preserved until a later cleanup. All physical action and
opposite orientation assertions are actual native table proofs.

## E1405.2. Exact little-endian increment and wrap, linked to the width boundary

`PulseArithmetic.lean` specifies the physical register cell encoding
`cell bs` for a finite little-endian Boolean word, and proves:

* `cell_zero`: all-zero Boolean width w is literally E1397's existing
  unary-readable `countCell w` physical layout;
* `fit`: actual pulse on `1^k 0 tail` yields `0^k 1 tail` in its
  fixed-width cell encoding, terminal4 and exact duration 2k+3;
* `wrap`: actual pulse on all-one word of length k yields all-zero word
  of the same width, terminal5 and exact duration 2k+3;
* `decompose`: every finite binary word has precisely a leading-ones
  prefix followed by zero or is all ones (existence of cases proved);
* `fit_value`, `value_all_true`, `value_all_false`, `value_bound`:
  standard little-endian value arithmetic for these exact word changes.

The mode controller can maintain a persistent overflow bit alongside
the residue, with update `advance`: increment residue modulo 2^w, and
set the bit iff it was already set or the increment wraps. This
mathematical update is proven to agree with the actual fit/wrap word
semantics via the stated value equations. `advance_state`,
`pulses_exact` prove recursively from zero that after n pulses the
residue is n modulo 2^w and persistent overflow is exactly 2^w<=n. For
positive legal old state count q, E1349 established

    widenPad(q) iff 2^width(q) <= q+3.

`exact_mode` now proves the q+3 pulse recurrence's overflow bit equals
that exact original serializer widening mode, not a proxy or case
heuristic. It is a mathematical controller specification and exact
physical single-pulse component, not yet the fixed native q+3 loop.
Eight actual native controls pass across both orientations, fit/wrap,
short/long carry, nonempty input and output.

## E1405.3. Concrete remaining executable controller

Starting from the E1397 endpoint, preserve the existing output and
orientation, move the native input head left to its unique input symbol
0 (physical origin), then read q true state-count header bits from
left to right. Each true symbol causes exactly one actual pulse while
retaining the orientation. On the false delimiter advance to the
original body cursor q+2, and add three further actual fixed pulses
without moving the cursor. The native controller can stop pulsing at
first overflow and only finish raw cursor recovery, or carry a
persistent overflow tag through further pulses. To recover unary width
for row-body work, physically clean each nonblank binary digit back to
trit1, preserving marker and both heads/cursor, and retain the mode in
finite control or a dedicated aux trit. Select old/new row width branch
and add fixed 12-action-bit count afterward. The source pulse is
verified here; input rewinding/q+3 scheduling, repeated live relocation,
mode-flag storage/cleanup, and whole raw-header link remain executable
proof obligations. No claim of a full actual `widenPad` native compiler
or general WRep or PV1 independence theorem is made yet.

## Replay

Lean 4.26.0 local earlier clean Std-only closure with E1389 reader.
BinaryPulse compiled; PulseArithmetic checked freshly. Eight principal
axiom probes ordinary Lean kernel axioms only, no sorryAx or compiler
trust (fixed table legality uses kernel decide). Eight actual native
execution controls passed; hashes retained. No Mathlib, commits, remote
changes or pushes.
