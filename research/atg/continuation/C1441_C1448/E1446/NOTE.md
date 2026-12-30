# E1446 — Actual row-width register extension and occupied-mode-tape body re-emission

## E1446.1. Add the six fixed two-bit search action fields

`ExtendWidth.lean` defines a legal 15-live-state (540-row) original
native search table per physical orientation, independent of the mode
value. Starting with old unary width w on its actual work register,
opposite auxiliary tape with marker2 at origin and mode trit at cell1,
heads origin, it advances to the blank after w ones, appends exactly
12 real unary cells (one physical write per cell), rewinds the active
head to origin, then advances to cell1 for the old-row reader. The
other tape is preserved physically (including its nonblank mode
flag), its head stays origin, raw input cursor and output unchanged.
`run` and `live` prove exact 2w+26 ticks and strict live-prefix,
`run_native` identifies the resulting width as actual old search
`rowWidth(q)=width(q)+12`. Capacity T>=w+12 suffices for the extension;
row-body stage needs T>=w+13 to inspect its trailing blank cell.

## E1446.2. Genuine row-copy controller with occupied auxiliary tape

`AuxRowPad.lean` adapts the E1333 native row controller to the actual
E1430/E1438 work layout. A fixed legal three-live-state (108-row)
table for each orientation/mode has the same logical row timing and
append actions as E1333, but rewrites inactive work-origin trit2, not
blank0, and holds inactive head at origin. Mirroring swaps the real
physical scanned work trits, writes and movement actions. `rule_exact`
and `apply_preserving` prove actual native lookup and physical action
transport. The entire E1333 row timing path was replayed in this
explicit new layout, not applied under a false blank-aux premise.
`row_run`, `rows_run`, `body_run` prove actual row copy for arbitrary
old rows of the fixed supplied width. The actual append output is one
false prefix per row iff pad=true, then the complete original row bits;
no additional prefix when pad=false. Work cells and heads preserve
register width/flag, and input advances exactly through old rows.

`native_old_body` specializes to any legal original search table H:
raw actual input is the original unary header followed by original
serialized row body, start cursor H.q+2, output already widened
unary header `1^(H.q+2)0`. `reemit_body` (previous E1333 arithmetic
wire equality) identifies the actual emitted body with
`FlaggedWire1325.widenBody H.q D`. Exact endpoint is EOF cursor,
active head1, aux head0, full physical registers unchanged, output
widened header followed by precisely widened old body. No new external
input word is supplied. The three-state code's pad parameter is required
to agree with actual mode flag; the theorem uses `widenPad H.q` and
preserves that genuine aux flag throughout.

## E1446.3. Actual extension-to-old-body link (both orientation/mode cases)

`ExtendBodyLink.lean` concatenates the physical 15-state extension and
3-state body reader into one legal parser-certified actual fixed
**18-live-state, 648-row** original native table per supplied physical
orientation and mode. `linked_prefix` redirects the extension terminal
to the genuine body reader entry, using strict preterminal prefix and
actual physical invariant. `run` proves one actual execution from the
E1438 physical state interface (old-width register, occupied matching
mode flag, original body cursor, previously emitted widened header).
After executing all old rows, final common YES state18, exact widened
header/body output, row-width register and mode flag preserved. No
state reset between extension and body stages. Four actual complete
original-table controls passed for q=1 (widen) and q=3 (no widen), both
physical orientations. Exact elapsed for legal H.q=q is

    2*width(q)+27 + 36*q*(2*(width(q)+12)+3),

since search has 36 physical rows per live state, and capacity
T>=rowWidth(q)+1. This is O(q log q) stage time and O(log q) stage
work capacity; original true-origin width prep still requires O(q)
capacity. For the complete eventual serializer choose at least
T>=max(q+2,width(q)+13), subject to final framing/tail requirements.

## E1446.4. Remaining actual junction and tail

The body source is genuinely mode-aware in its physical layout and
correct padded output, but the code parameter still selects which of
the four orientation/mode source tables is used. The E1438 actual
true-origin prior source emits the matching header and holds the literal
physical data required. **Not yet linked into one fixed true-origin
body machine:** native dispatcher must inspect tape0 cell2 (old width
>=2 q>0) to detect orientation, then inspect the opposite tape cell1
(trit1 vs2) to detect actual mode. This dispatch must restore input and
heads and choose correct live block; strict live-prefix of entire
body stage is not yet separately formulated. The emitter presently
ends on EOF with only widened old rows output; append 72 flag rows
with correct widened destination and outer marked framing. No full
variable WRep, native interpreter, independence or PV1 object-theory
claim is asserted. Current results close actual register extension
and occupied-aux row-copy mechanisms, not their final unified source.

## Replay

Lean 4.26.0 against E1422 rebuilt chain plus E1430/E1438 actual checked
sources. ExtendWidth and AuxRowPad compiled; ExtendBodyLink freshly
checked. All principal axiom probes contain only ordinary Lean kernel
axioms, no sorryAx or compiler trust. Four actual complete body-stage
controls passed. Replay script extends E1438 verified source order;
written from exact local commands, not independently rerun from empty.
Source/log hashes retained. No Mathlib, commits, remote changes or pushes.
