Cycle1064 exact owner checks: physical native MFV input loading and
per-gate execution are now completed (26 theorems).
PaperIMFVNativeLoad proves actual delimiter transition, physical scan to
right end, exact reverse copying of all leaf data by unary tally, and
two-step handoff to state5. It verifies valid raw header/marker
relations and no simulated inputs.
PaperIMFVNativeGate proves actual state5 choice, left rewind across
contiguous unconsumed values, physical erased-blank recognition, both
single-cell pops and gate result, scan to the next blank tail, and one
append. actual_gate composes the real physical operations with exact
elapsed count 2*rest.length+7 = 2*v+5 for gate v.

PaperIMFVNativeFinish contains complete drafted composition: entire
load cost 4*a+5, loop summation (a-1)^2+6*(a-1), final two steps,
actual raw/marked value agreement, total a^2+8*a+2 within
(F.length+2)^2, first native terminal extraction via pad_iterate, and
standard two-sided independence. If not kernel checked before freeze,
this file stays .lean.draft, with no final theorem claim. Unconditional
nonproof from previous cycle remains completed; standard truth and
two-sided independence require this last whole native execution proof.
