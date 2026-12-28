# E1349 — Actual destructive unary halving in both physical tape orientations

The E1341 physical old-body serializer expects an explicit unary
old row-width header and selected one-bit destination-width-advance
mode. This cycle works on the missing q-to-width computation. It
establishes a genuinely executable native primitive for that
calculation and an exact arithmetic repeated-halving contract.
It does not yet claim a complete variable q-to-width controller.

## E1349.1 — One actual destructive unary division by two

UnaryHalve.lean implements a fixed legal four-live-state search table
(144 actual native physical rows) operating on two work **registers**.
Each register consists of trit 2 at physical origin, its unary ones
at cells 1 through its length, and a blank suffix. Both work heads are
at true origin. The source register has n unary ones, destination
register has zero unary ones. External input head h is arbitrary and
within the original input budget, and genuine native append-only
output is empty.

The native pass:

1. advances both heads to their first possible unary cells;
2. reads each actual source 1, erases that physical cell, and moves
   source head right;
3. on every second such source cell, writes a real unary 1 into
   the destination and advances its head;
4. at the source blank sentinel, enters a rewind loop, moving both
   heads left independently until each detects its own origin marker;
5. terminates at genuine native YES, keeping both origin markers.

The pass's actual row selection is proved by `actual_rule`. The
checked `process_step` establishes the precise loop invariant for k
consumed source ones: source prefix of length k erased, source head
at k+1, destination contains exactly floor(k/2) ones with head at
floor(k/2)+1, finite control is even or odd according to k modulo 2.
No external advice, supplied half-register, or invented output is
used.

The main checked `halve_run` proves entire actual endpoint after

```text
2*n + 4
```

native ticks: tape zero is empty except for original marker, tape
one has floor(n/2) unary ones and its original marker, both heads
are at true origin. This includes n=0 and n=1. The external input
cursor is unchanged and append output stays empty throughout.
The physical space condition is T>=n+1; a larger containing native
certificate additionally charges actual elapsed ticks.

The checked `halve_live` proves all strict predecessors live, so
`halve_first` gives exact first terminal time (not merely endpoint)
2*n+4 in every supplied simulation horizon that covers it.

## E1349.2 — Physically mirrored native pass eliminates register copying

A second fixed legal four-state table, `mirrorCode`, swaps actual
scanned work symbols and actual write/move action fields. It is not
just a mathematical reassignment of source and destination after the
computation. Checked `mirror_step` relates the true mirrored native
transition to the actual original pass under physical tape/head swap;
the defaults use the original native movement conventions.

The checked `mirror_halve_run` proves the corresponding whole
native trajectory in exact 2*n+4 ticks: original contents n in
tape one become floor(n/2) in tape zero, tape one is cleared to its
origin marker, both heads return to origin and the external cursor
and true append output are unchanged. The checked `mirror_halve_live`
and `mirror_halve_first` give exact first-terminal time.

Thus the output register of one orientation is exactly the input
register layout required by the opposite orientation. No data copy
or new physical input tape contents is needed between passes; a
future enclosing controller must redirect terminal to appropriate
next live orientation and supply its stop test/width-count output.

## E1349.3 — Exact width/mode mathematics and actual primitive-work bound

The native serialized destination width is width(q)=log2(q+1)+1.
The checked recursive `rounds_exact` proves that repeatedly
halving the natural n until n<2 gives exactly Nat.log2 n.
The checked `widthFromHalves_exact` proves

```text
width(q) = rounds(q+1) + 1.
```

To determine E1333's exact zero-prefix mode after adding two live
states, compare the derived widths for q and q+2 (the two input
unary counts are q+1 and q+3). `modeFromHalves_exact` gives exact
equality to the existing widenPad predicate. A useful alternative
checked by `mode_threshold` for legal q>0 is

```text
widenPad(q) = true iff 2^(width(q)) <= q+3.
```

This characterizes growth as crossing the next binary power boundary;
the E1333 width_delta theorem guarantees growth only 0 or 1.

The checked `halvingWork_bound` bounds the sum of the actual
per-pass 2*m+4 costs of halving m until m<2 by 8*n. This is a bound
on the actual primitive work of all half passes, in terms of the
unary n, excluding future driver stop checks, state-link overhead
or header initialization. It is not a bound for arbitrary compact
binary n. The arithmetic recurrence is checked independently of
finite native controls.

## E1349.4 — Remaining exact physical q-to-width driver

The current actual half-pass modules require the source unary count
and both origin markers as physical initial register data. They are
already executable in both directions. The next needed enclosing
controller:

1. reads original marked source unary state header q and creates
   initial true physical counts q+1 (and q+3 for mode, or preserves
   enough information for the threshold test), initializes both
   origin markers; charges that preparation;
2. tests count at least two at each round, alternates the two actual
   native halving orientations while redirecting their first-terminal
   state into next live entry, counts half passes as unary width
   output and supplies the final +1; keeps exact original input cursor;
3. transports the width count and true pad mode to E1341, and emits
   actual q+2 unary descriptor header, 72 flag rows and outer marker.

This cycle gives the two actual physical half-pass row tables,
full trajectories and first-terminal times; the arithmetic driver
contract is exact, but its actual combined orientation-control
loop, stop/count/header logic and final tail framing are not yet
compiled. It does not itself establish WRep of the complete variable
marked source serializer. No new bounded-arithmetic independence
result is claimed.

## Replay

Fresh Lean 4.26.0 replay against E1333's clean Std-only build
passed every new declaration. Fourteen principal axiom probes
reported no sorryAx, only propext/Classical.choice/Quot.sound as
applicable. Twelve finite controls passed: seven actual original
complete native configurations across n=0,1,2,3,7,8,31, one
width/mode comparison sweep over q=0,...,39, three mirrored actual
complete native configurations, and a mirrored exact first-terminal
time. Configuration comparisons include physical cleared/halved
register cells, both origins, preserved external input and empty
output. See UnaryHalve.log. No remote changes.
