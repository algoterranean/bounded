# E1381 — Actual unary binary-width emission from the raw descriptor

## E1381.1. Counted fixed cyclic source table

E1374 produced a single physical alternating halving controller, but
its output was empty. `CountedCycle.lean` changes only the append-output
action (slot 5) of each of the 648 rows of that exact 18-live-state
controller. Every original destination, physical work write, work-head
movement, and input-head movement is preserved. It sets the append action
to 2 (append true) exactly on transitions arriving at global states 0, 9,
or 18: the opposite orientation entries or combined final stop. All
other rows set append action 0. The fixed resulting table is legal and
parser-certified. Its legality and the finite local no-return-to-zero
property were checked by kernel `decide`, not assumed and not dependent
on `native_decide` compiler trust in the theorem statements.

`rule_map` proves actual row selection for the transformed table;
`set_early`, `set_last`, and `apply_map` show the physical action-slot
change has exactly the claimed effect, including on arbitrary original
output prefix o. `local_nozero` and the actual local next-destination
membership/bound ensure that arrival at 0 or 9 can only be a redirected
positive terminal, never an interior transition. Arrival at 18 is the
redirected terminal for the failed threshold test. `step_local` and
`iter_local` transport the real physical trajectory and prove exact
output effect at each prefix within a local pass. This is not a
post-hoc mathematical count of the recursion; the bits appear in the
actual physical native configuration output field.

## E1381.2. Exact arbitrary-length physical emission

`positive`: n>=2, T>=n+1 -> one real positive pass after 2n+8 ticks,
active orientation flipped, original input cursor preserved, append
exactly one true bit to existing o. `negative`: n<2, T>=2 -> real stop
after four ticks, counters unchanged, append exactly one true bit to o.
The final true implements the width +1 correction without a separate
initial output routine. Recursive `run` and `run_log` prove that the
same one fixed cyclic code runs for exactly E1374's time(n), ending
with the same physically specified counter layout and output

    o ++ replicate (floor(log2 n)+1) true.

Exact all-input endpoint theorem assumes h<=|F|+1 and T>=max(2,n+1).
It works for both orientations and arbitrary output prefix (zero, one,
and larger n). The counted variant's endpoint time is verified; the
baseline strict-first-terminal theorem is E1374. A standalone strict
first-terminal theorem for the transformed counted variant has not yet
been formulated, although its local step simulation preserves physical
states through each pass.

## E1381.3. True original raw header directly emits unary width(q)

`HeaderCountLink.lean` links E1357's true-origin original state-count
header extraction directly to the entire counted cycle. This is a
21-live-state, 756-row actual original native search table with no
externally preinitialized register. On raw native payload `1^q 0 ++ D`,
from actual `initial`, at capacity T>=q+2, it reads exactly the original
state count, performs the requisite physical destructive cycles, and
ends with active register 1 (other empty), both heads zero, unchanged
body cursor q+2, and actual output

    replicate (width q) true,
    width q = floor(log2(q+1))+1.

Elapsed is exactly 2q+3+time(q+1) <= 14q+19. This theorem is independent
of the arbitrary suffix D. `ready_inv` derives the actual physical
configuration from the preceding native header execution. A distinct
outer marked-code framing/unmark stage would still be required for a
marked rather than raw input payload.

## E1381.4. Scope and next steps

The old raw descriptor-to-physical **unary width output** interface is
now verified, closing the primary previous E1374 gap. It does not yet
convert that output into the physical reusable row-width register
(width+12 fixed action bits), compute separate q+2-width mode,
physically emit the q+2 state header or 72 flag rows, or add outer
framing. In particular, a native output tape is append-only: producing
unary width there does not by itself put it on a readable work tape for
subsequent stages. Any continuation that uses this count must explicitly
stage it through actual native output normalization/loader or maintain
a separate readable register from a redesigned machine. No generic
variable WRep, native interpreter or PV1 nonprovability is asserted.

## Replay

Lean 4.26.0 against E1357 freshly built Std-only closure and E1374
checked source modules. CountedCycle compiled; HeaderCountLink checked.
All nine principal axiom probes report ordinary Lean kernel axioms only
(`propext`, `Classical.choice`, `Quot.sound` where applicable), neither
`sorryAx` nor compiler-trust axioms. Fixed finite table legality and
local destination classification use kernel `decide`. Twelve actual
native regression controls passed (eight counted cyclic, four true
origin header-count), including both orientations and nonempty output
prefix. Logs and hashes retained. No Mathlib, commits, remote changes.
