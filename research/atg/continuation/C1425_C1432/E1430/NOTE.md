# E1430 — One actual true-origin native source for readable width and q+2 widening mode

## E1430.1. Strict actual prior live paths

`ReadableLive.lean` proves all strict earlier configurations live for
E1397's complete true-origin readable-width source, including the
orientation dispatcher and both physical reader blocks. `CleanModeLive.lean`
proves the corresponding strict live-prefix for E1422's complete physical
mode-and-cleanup source, including its mode-selected cleanup blocks.
Both results use actual native branch/suffix relocation and component
trajectory lemmas. No prior local terminal is silently run as a live
state. These are exactly the prerequisites for the next legal source
terminal redirection.

## E1430.2. Actual second-cell orientation discriminator and both mode blocks

For every legal original q>0, old width w=width(q)>=2. At E1397's
physical endpoint the width register has w unary cells and the opposite
auxiliary tape has one unary cell; unlike the earlier first-cell
orientation test, both first cells are 1. `WidthOrientation.lean` reuses
the actual E1365 five-live-state native threshold code in its physical
tape0 orientation. It scans physical tape0 cell2 and rewinds, preserving
both full work tapes and heads, input cursor and arbitrary existing
output. `run` and `live` establish exactly four actual transitions, YES
state5 iff tape0 contains the width (nonblank second cell), NO state6
iff tape1 contains the width (blank second cell). `ready_mode` uses the
literal physical unary-zero encoding identity from E1405, not a
postulated initialization or data copy.

`WidthModeLink.lean` defines the actual fixed 57-live-state (2052-row)
original native table containing the physical detector and both previous
26-state orientation-specific mode/cleanup sources. The detector exits
to the correct live block; both mode sources ultimately exit common
real terminal57, with mode stored on the opposite tape cell1. `dispatch`
and `modes_run` verify exact source relocation for the two branches,
`run` proves one physical execution of this fixed table from the E1397
ready configuration. No orientation value is supplied to the runtime
control: the parameter in the theorem specifies the actual starting
physical arrangement, and the table chooses its own branch by tape
inspection.

## E1430.3. Full fixed original native source from raw descriptor

`HeaderWidthMode.lean` joins E1397's true-origin 29-live-state original
native width source to the above 57-state source, producing one fixed
**86-live-state, 3096-row** original native search table, legal and
native parser-certified. From actual `initial` on raw old descriptor
payload `1^q 0 ++ D`, for q>0 and T>=q+2, `run` proves the actual
single source trajectory ends in terminal86 with:

* original width w=width(q) physically materialized in one actual
  origin-marked work register as exactly w unary ones;
* opposite origin-marked register cell1 contains trit1 iff no width
  expansion and trit2 iff widening; the flag equals exact original
  `widenPad(q)` (i.e. q+3>=2^w), all other cells specified;
* both work heads at origin, restored original raw descriptor-body
  cursor q+2, and output still `replicate w true` from the width stage.

The actual orientation is determined by the halving/reader trajectory,
then physically detected; no hypothetical externally selected source,
state reset, extra tape, or new external input occurs. The raw suffix D
is arbitrary. `elapsed_bound` gives exact stage elapsed (width + four
orientation probe ticks + native mode/cleanup source) at most

    q*(2*w+4)+17*q+8*w+45,

thus conservative O(q log(q+1)) time and O(q) work-tape capacity T=q+2.
Eight full true-origin actual native controls passed for q=1,2,3,5,6,7,
8,14, both mode values and orientation choices. `FullLive.lean` proves
strict live-prefix through both complete oriented mode blocks, actual
detector and prior width stage; `first` proves the entire actual
86-state source's **first** terminal is exactly the stated elapsed,
for any horizon at least that elapsed. This closes strict path scope
needed for later source branch linking.

## E1430.4. Scope and next work

The actual true-origin raw descriptor-to-readable-width-and-widen-mode
source is now closed for positive legal state count q. q=0 is excluded
because width(q)=1 makes cell2 orientation test ambiguous; legal original
codes require q>0. The original outer marked wire still needs an actual
unmark stage. Work tapes are fully specified, but mode true uses trit2
in aux cell1 as well as origin; subsequent code must read/clear that flag
before using aux marker-only origin search. Old row width equals w+12,
q+2 header emission and 72 flag rows remain. Most importantly, output
from this preparation stage is `1^w`, not already the new descriptor.
For a true serializer, likely first build a **silent projection** of
this exact source: change only append-action slot5 to 0 in every row,
prove actual rule and physical trajectory independent of config output,
with erased output and identical input/work states; explicit counted
cursor moves are already part of the real table. Then emit q+2 header
only after native width/mode prep (or design a full output reset
mechanism). This is a suggested next theorem, not verified in E1430.
No full variable marked-code WRep, native interpreter, object-theory
bridge or independence result is asserted from this source alone.

## Replay

Lean 4.26.0 against E1422's restored/rebuilt local Std-only dependency
closure. ReadableLive, CleanModeLive, WidthOrientation, WidthModeLink,
HeaderWidthMode freshly compiled to `.olean`; FullLive freshly checked.
All principal axiom probes in six logs report ordinary Lean kernel
axioms only (propext, Classical.choice, Quot.sound where applicable),
no sorryAx or compiler trust. Eight actual native full-origin controls.
`replay.sh` extends the exact E1422 replay order with these six modules.
It is written from the successful sequence, not itself rerun into a
second fresh directory. Source/log hashes retained. No Mathlib, commits,
remote changes or pushes.
