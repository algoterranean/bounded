# E1454 — Fixed true-origin actual widened header and every widened old row

## E1454.1. Exact strict physical row-body path

`BodyLive.lean` proves strict earlier-live configurations of the actual
E1446 occupied-mode-tape row controller, repeated old rows, and full
linked width-extension + old-row source. The proof uses the exact
physical row start/copy/rewind phases, including final EOF, then actual
prefix/suffix transport through the width-extension entry. This closes
strict source-label condition needed to connect additional live blocks.

## E1454.2. Real runtime orientation and stored-mode inspection

`BodyOrientation.lean` adapts the verified physical four-tick tape0
second-cell discriminator to the actual occupied auxiliary flag tape.
Width>=2 for q>0, aux cell2 blank, even when aux mode trit at cell1 is
2. It reads actual tape0 cell2, selects YES state5 for width on tape0
and NO state6 for width on tape1, rewinds physical tape0 head to origin
and preserves both entire work tapes, cursor, and output. `ModeProbe.lean`
is a legal two-live-state native source per physical orientation. It
moves the logical auxiliary head to real cell1, inspects trit1/no-widen
or trit2/widen, then rewinds to origin. YES state2 for no-widen, NO
state3 for widening, exactly two actual ticks. The physical mode register
is preserved, not supplied as external action choice. Both probes have
strict actual earlier-live theorems.

`ModeBodyLink.lean` constructs real 38-live-state orientation-specific
sources: a two-state physical mode probe followed by two complete
18-state extension/body tables (pad=false/true). The probe terminal
redirects to the correct live body source, and both body sources
ultimately exit common real terminal38. `ModeBodyLive.lean` proves
strict earlier-live of this actual combined path. `BodyDispatchLink.lean`
combines the five-live-state orientation detector and two 38-state mode
sources into one fixed legal **81-live-state, 2916-row** actual original
native body dispatcher. The real native source inspects width orientation
then stored aux mode and executes the matching one of all four actual
orientation/padding paths. No external orientation or reset required.
The theorem's `mir` parameter specifies starting physical arrangement,
not a runtime code selector. Exact elapsed is six probe ticks +
E1446 extension/body duration.

## E1454.3. Complete true-origin widened old-descriptor output

`WidenBodyFull.lean` joins E1438's 90-live-state actual widened-header
source to the above 81-state body dispatcher. The resulting one fixed
**171-live-state, 6156-row** original native search table is legal and
exact native parser-certified. For every legal original search H with
positive state count q, capacity T>=max(q+2,rowWidth(search,q)+1),
from the actual `initial` configuration on original raw descriptor

    1^q0 ++ bodyBits(search,q,H.rows),

it emits exactly

    1^(q+2)0 ++ FlaggedWire.widenBody(q,old-body).

Here every old physical serialized row has been actually re-emitted
with its destination width increased by one leading false bit iff
required; the six two-bit action fields are copied unchanged. The
physical output is not a mathematical returned stream. The final
actual original YES state171 has active row-width register w+12
(where w=width(q)) and head cell1; opposite auxiliary mode flag at
cell1 and its head origin; original input cursor at EOF; all physical
work cells and output specified. `run` proves the full native execution
from true origin, no state reset or supplied orientation/mode flags.
`elapsed_bound` proves conservative total time at most

    q*(2*w+4)+19*q+8*w+51 + 6
      + (2*w+27+36*q*(2*(w+12)+3)).

This is O(q log q) actual native stage time and O(q) work tape
capacity for original descriptor code state count q. `FullBodyLive.lean`
proves strict earlier-live of both actual orientation-selected mode
paths, actual detector, previous widened header stage, and their
whole true-origin concatenation. `first` proves exactly the stated
first terminal for every larger allowed horizon. Five actual full
true-origin controls passed (q=1,2,3,5,7 legal simple original tables),
covering both widening and non-widening cases and both physical
orientation choices.

## E1454.4. Scope and next work

Original raw descriptor widened-header plus all original rows now
implemented by **one actual fixed source from true origin**, with
actual orientation/mode probes. No new flag rows have been emitted
yet. The existing 171-state source currently terminates at EOF with
widened old body, not complete flag wrapper. Next use strict
FullBodyLive prefix to redirect old YES into real flag-row tail
emission. Need 72 additional rows with destination q+2 (common YES)
encoded at widened binary destination width, correct action blocks
for old YES/NO tags, and correct outer mark framing. The available
row register is old width+12 (old destination bit count recoverable
by removing 12 cells as appropriate) and occupied mode aux preserved.
No full variable marked-code WRep, outer marked payload, or native
full interpreter is asserted yet. No object theory or PV1 independence
claim follows from this engineering completion.

## Replay

Lean 4.26.0 against E1422 rebuilt chain and E1430/E1438/E1446 freshly
checked sources. E1446 ExtendBodyLink fresh compiled, then BodyLive,
BodyOrientation, ModeProbe, ModeBodyLink, ModeBodyLive, BodyDispatchLink,
WidenBodyFull freshly compiled, FullBodyLive checked. Principal probes
in logs ordinary Lean axioms only (`propext`, `Classical.choice`,
`Quot.sound`), no sorryAx or compiler-trust axiom. Five actual full
native controls passed. `replay.sh` extends exact E1446 source
sequence into a new empty directory (written from successful sequence,
not itself rerun from empty). Source/log hashes retained. No Mathlib,
commits, remote changes or pushes.
