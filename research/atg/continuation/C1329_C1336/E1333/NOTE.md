# E1333 — Physical variable-row body re-emitter and portable native proof replay

This cycle gives a lighter, genuinely executable native subproblem
for E1325's variable flagged-code serialization, and a new portable
replay path for the original-source status-aware SAT and canonical
record proofs. It does not count the unavailable Mathlib-heavy WRep
draft as checked.

## E1333.1 — New exact width boundary: no full destination decode necessary

An original legal search code has state count q>0. E1300 adds two
live states and the original native destination width is
width(q) = log2(q+1)+1. Fresh checked `width_delta` proves

```text
width(q+2)=width(q) OR width(q+2)=width(q)+1.
```

The argument uses exact binary log bounds and q>0; no numerical
destinations or program outcomes are presumed. Every live original
row has actual destination <=q+1, including its old YES/NO labels.
Hence if the new physical destination width grows, the correct new
destination is just one leading false bit followed by the old
destination bits; the entire original row-action suffix is unchanged.
If width does not grow, the original row bytes are identical.

Checked `reemit_row` proves the original old physical
rowBits equals exactly the E1325 widened-row encoding after that
optional zero prefix. `reemit_body` proves the full row sequence
identity, retaining the genuine old order and every action bit.
This is a useful simplification over the earlier draft variable
decoder/relocation–re-encoder: no per-row binary destination
decode and re-emit is necessary for this specific +2-state extension.
The 72 newly appended flag rows still require their actual new
destination and action bit construction.

## E1333.2 — Actual native variable-width old-body padding machine

RowPadNative.lean defines a concrete actual two-work-tape native
search controller with three live states (108 physical rows)
for each Boolean padding mode. It uses a variable explicit
physical unary old-row-width register on work tape zero:

- marker 2 at true origin;
- w ones marking the exact old physical row width;
- blank 0 suffix;
- the register head starts at cell 1, and the other work tape blank.

Its raw external input includes the old row body; actual input
head starts at the first body bit. The physical control is:

1. At row start, if input is not EOF, append one false output bit
   in pad mode (or no bit in identity mode).
2. Copy the actual input bit to the genuine append-only search
   output while advancing input head and unary register head.
3. At end of register, rewind it to the genuine origin marker,
   reset to cell one and return to row start.
4. At EOF at row boundary enter the actual accepting terminal.

All original output bits come from actual input scanning. Both
register and other work tape are preserved at every step;
no abstract computed destination is substituted for physical
row data. Actual native table legality and scanned-rule selection
are checked by `code_legal` and `rule_exact`.

The checked `row_run` theorem proves one complete row operation
takes exactly 2w+3 actual ticks, emits optional false then the
original row bytes, and restores register head to cell one.
It allows arbitrary prefix/suffix in the external word and
arbitrary previous accumulated output. The checked `rows_run`
composes an arbitrary list of equal-width rows, and `body_run`
adds the genuine EOF acceptance transition at one extra tick.

Finally checked `native_old_body`, for every original legal
search code H, uses the actual native raw old full code body
as input, width w=rowWidth(.search,H.q), and correct padding
mode widenPad(H.q). For physical space T>=w+1 it produces
exactly the E1325 variable widened original body in the actual
native search output, with genuine accepting terminal and
restored physical unary-register head, after

```text
H.rows.length*(2*w+3)+1
```

ticks. This is a genuinely physical variable-width old-body
serializer subroutine, not a claim about polynomial output size.
It uses two fixed finite controllers (one per mode); the unary
row width is variable physical data, not compiled into their
state count.

## E1333.3 — Scope and next step

The newly checked machine takes a supplied *preloaded physical*
old row-width register, selected correct pad mode, and the old
raw body (rather than the original marked header/body/marker
framing). It is not a WRep function of the entire arbitrary
marked source descriptor yet. The next actual subcomponents are

- read the literal unary original state header q and prepare
  the old row-width register w plus the selected pad flag,
  charge their preparation and preserve the true body cursor;
- emit the new unary header q+2, the 72 real new flag-row bytes,
  and the outer marker under the exact new row width;
- concatenate with the exact original-body native emitter and
  connect to existing variable normalization/linker with the
  constant actual StatusSAT code.

This can replace the older per-row decode and relocation in
the source-level E1325 WRep draft. It does not remove the need
to verify the physical header/width register preparation and
the exact outer code framing/represented serialization. T above
is physical space for this component, not an elapsed-time
certificate; an entire original native evaluation must separately
charge its true ticks and record constraints.

The new module was freshly replayed in Lean 4.26.0. Eight printed
principal theorem probes use only propext, Classical.choice and
Quot.sound where required, and none uses sorryAx. Six native
execution controls all passed, including full old legal native
row bodies with both a width increase and an unchanged width,
multiple generic rows, single-bit rows and empty body. The
controls compare entire physical configurations including actual
append-only output, terminal, input and register positions, and
both work tapes. See RowPadNative.log.

## E1333.4 — Portable clean replay path

The new replay_std_native.py script has an explicit ordered
source manifest and builds the relevant pinned Std-only native
physical modules and E1276/E1284/E1292/E1300/E1308/E1317/E1325/E1333
proof modules into an initially empty caller-selected directory,
holding no Mathlib, Lake or external package dependency.
It checks the exact Lean 4.26.0 version, records SHA256 for every
source, saves each module's full log, and fails on a nonzero
Lean exit or sorryAx in axiom output. It never deletes an
existing build directory and makes no network or remote changes.

Example from the repo root:

```sh
python research/atg/continuation/C1329_C1336/E1333/replay_std_native.py \
  --lean /path/to/lean-4.26.0/bin/lean \
  --build /path/to/new/empty/build
```

The default path checks all proof modules and their embedded
controls. Add --with-sat-controls for the five optional more
costly actual SAT finite runs, already checked in E1317.
The script deliberately excludes the unavailable
FlaggedWRepDraft.lean and the older source-level
PositiveNativeRecord.lean heavy draft; it does include the
actual native original-source status-aware SAT verifier,
its original canonical packed records, the exact mathematical
variable raw flagged descriptor transform, and this new actual
native variable-row body re-emitter.

A fresh independent rebuild into a newly created empty directory
**completed successfully: all 29 modules passed in 116.3 seconds**
using Lean 4.26.0, with no sorryAx in any module log. The default
replay excludes optional costly SAT finite controls; their earlier
E1317 actual execution log remains separate evidence.
portable_replay.log records the complete fresh replay, source_manifest.json
records the precise source SHA256 inventory, and clean_logs contains
each clean module log. The individual RowPadNative.log and earlier
cycle logs remain distinct evidence. No remote changes.
