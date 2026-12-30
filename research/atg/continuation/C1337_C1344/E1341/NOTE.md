# E1341 — True-origin physical unary-width header loader and linked old-body serializer

E1333 proved an actual native variable-width row-body re-emitter
assuming a supplied preloaded unary-width register. This cycle
constructs the real native header loader and links the two in the
original **search** configuration model. There is no separately
preloaded register in the resulting native executable piece.

## E1341.1 — Actual physical width register from a literal header

The legal constant three-live-state native search loader in
WidthRegister.lean starts at the true original native initial
configuration on the raw input

```text
F = 1^w 0 ++ D
```

where the unary header supplies the old physical row width w and
D is the raw body. This is the explicit **width header**, not yet
the original marked machine's unary state-count q header.

The loader starts with blank work tapes and output. It physically
writes marker trit 2 at tape-zero origin, advances the input
head and work head, scans each actual unary true bit and writes
one trit 1 at each successive work-tape cell. On the actual
false delimiter it advances the input to the first body bit and
rewinds the work head through those actual register cells,
detects the marker 2 at the genuine origin and moves to its
first counted cell.

Fresh `loader_run` proves the complete actual native endpoint
after exactly 2w+3 steps:

- terminal label 3 in the standalone loader;
- external input head w+2, precisely the first body position
  under the original one-based native input cursor;
- tape-zero head one and exact physical countCell w register
  (marker 2, w ones, blank suffix);
- other work tape blank, head zero; genuine append-only output empty.

The checked `loader_live` proves every strict predecessor is
live. The exact write and physical head movement are checked,
including register growth independently of the body bits. The
provided physical space condition is T>=w+1. This is not an
abstract initializer or a representation of a separately trusted
width register.

## E1341.2 — Actual search (not decision) branch composition

WidthBodyLink.lean adapts the existing pinned actual native
decision-code branch and shifted-tail trajectory lemmas to the
original search-machine configuration and row syntax. Its
search rows preserve the genuine append-only output action.
The linked machine is the actual concatenated/relocated table

```text
branchCode WidthRegister.code (RowPadNative.code pad) 0 4
```

with six live states; loader YES goes into the first live
row-body state, while loader NO is relocated to final NO.
Both physical code legality and exact native parser roundtrip
are established.

The checked `linked_prefix` transports the complete true-origin
physical loader trajectory into the actual combined table,
relocating only its terminal state to the old-body entry, not
resetting any register or external cursor. The checked
`linked_body_inv` derives the actual body's preloaded native
invariant *from the completed loader run*. The checked
`suffix_iteration` transports each actual original search step
in the continuation through state relocation; original search
append actions and tape geometry remain unchanged.

The principal `linked_body` theorem then gives the exact
actual true-origin run for any finite list rs of complete raw
rows of common width w>0 and either explicit padding mode.
Feed one external input

```text
1^w 0 ++ rs.flatten
```

into one actual linked search code. After
2w+3 + rs.length*(2w+3) + 1 physical ticks, the machine is in
genuine accepting state 6 and its **actual append-only output**
is precisely the old rows with optional one false prefix per
row. The actual input cursor is at EOF, the counter register
is preserved at head one, and the other work tape remains
blank. This proves the old-body re-emitter is executable from
a genuine original initial configuration with the unary-width
header provided as ordinary input; no external input is swapped,
no separately chosen second machine input is supplied, and
no physical register preload is assumed.

The standalone loader first-terminal property is checked.
The complete linked theorem gives the exact actual endpoint
after the specified ticks; this cycle does not separately
assert a linked-body strict-predecessor first-terminal theorem.

## E1341.3 — Exact old-table wire re-emission with true origin

The checked `linked_old_body` instantiates arbitrary original
legal native search code H. Set w=rowWidth(.search,H.q) and use
the actual old body D=bodyBits(.search,H.q,H.rows), together
with E1333's mathematically exact pad flag widenPad(H.q).
On external input widthHeader(w)++D, the actual linked source
produces exactly FlaggedWire1325.widenBody H.q D, the entire
original-row part of the new flagged code at the new destination
width. The old code's row objects and action bits are untouched;
the physical emitter either copies an unchanged row or adds
one leading false bit to that row. The actual final
configuration and complete raw output are checked, not merely
their lengths.

The checked `linked_elapsed_linear` proves the above actual
elapsed tick expression is at most five times the length of
the supplied raw width-header/body input (w>0). This is a
real explicit time bound for this fixed native helper, not
an inferred runtime for arbitrary descriptor transformations.
The physical space condition remains T>=w+1; in an entire
terminal certificate one additionally budgets all actual ticks.

Six concrete original native execution controls passed, starting
from true native initial state: padding and identity modes on
two rows, width-one rows, empty row body, and two entire legal
old source table bodies (one destination-width increase and one
unchanged). The controls compare full physical endpoint
configurations, not merely output bits. Three principal probes
from WidthRegister.lean and six from WidthBodyLink.lean report
no sorryAx, only propext/Classical.choice/Quot.sound as applicable.

## E1341.4 — Remaining original marked descriptor pieces

This is a concrete executable variable-body subroutine and
explicit raw width header loader, not yet the full WRep
transformation from arbitrary marked source descriptor E.
The remaining work is now sharply specified:

1. Parse the original unary state count q from its original
   marked descriptor and compute physical row width w from q,
   with the exact width-change mode from E1333. Produce the
   explicit width header or equivalent physical register as
   part of the actual compiler, not given as a mathematical
   hint. E1341 handles supplied unary w, not q→w.
2. Emit the full actual new unary header q+2, 72 correct genuine
   flag-row bytes in new destination width, and outer marker.
   E1341 emits the widened old physical body, not those other
   descriptor fields.
3. Preserve the actual source-status-aware E1317 normalization
   and original native SAT verifier path and its E1325 exact
   terminal/clock records during full variable serialization.
   The heavy E1325 WRep draft is still a separate source draft;
   no new complete WRep theorem is claimed here.

## Replay

The E1333 clean Std-only replay (29 modules) provides the real
RowPadNative, CanonicalDeadline and PaperIIComparator oleans.
Compile WidthRegister.lean into that build path, then replay
WidthBodyLink.lean using Lean 4.26.0, no Mathlib or network.
WidthRegister.log and WidthBodyLink.log record the successful
fresh invocations and native controls. No remote changes.
