# L3586 — actual paid candidate step and exact live-width guard

Prior L3578's blanket tape0 quiet condition on state28 was false.
Use actual measured tape3=1 at live width growth; state28 then
preserves the flag and its head. flagGuardRow3586 obtains the actual
guard from read uniqueness; growWidthFlag3586 composes state22
carry prefix, guarded 28 and state35 return. rejectOrdinalGuarded3586
handles actual same-width increments and live growth (exhaustion
separate, not erased). paidCandidateStep3586 composes genuine
state8 paid test with the actual first rejection/carry and next
ordinal state8 or full exhausted branch. Uses PrefixGood.shape to
obtain the actual bounded cursor and conservative horizon for carry;
does not assume future ready frame.

CapSyntax3586 supplies literal PA first-order exact formulas for
zero/one/two paired bits, the cap split into paid and consumed
sections with both markers, witness, blank tail and measured-width
actual tape predicates. All are meant for the ultimate literal PA
induction over arbitrary represented candidate counts. Remaining:
assemble full readiness syntax (state, heads, flag, frame, candidate
length/ordinal and ranges) and literal repeated step induction;
explicit cumulative time bound and status at cap exhaustion. No
complete positive-search solver or PA independence theorem.

11 exact source checks independently materialized from author
source deltas, identical hashes; no errors/sorryAx. Two harmless
unused if_neg simp lints on replay. Native controls: 1944 state22/27
tape0 echo, 3888 state22/27/28/35 tape4 echo, 648 state22/35
flag0 quiet, 108 state28 actual scan0=0,scan3=1 guard, total 6588.
