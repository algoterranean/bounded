# E1374 — One fixed, physically cyclic halving table and its raw-header link

## E1374.1. Strict live paths and concrete invariant

`PassLive.lean` removes the previous need to postulate the readiness
invariant for a joined threshold/halver begun in its specified marked
register layout. `ready` and `pass_ready` prove the actual native `Inv`
for arbitrary time index i and legal external cursor; both work heads
are zero, output empty, tape lengths and every physical ternary cell
specified. A capacity bound n+1<=T is still required for the physical
halving trajectory, and T>=2 for probing second cell.
`threshold_live` proves all first four pre-exit steps of the joined
threshold are live in the 9-state linked table. `positive_live` proves
all strict pre-exit configurations along the entire positive path
(2n+8 transitions) are live; it combines the actual prefix branch
transport and physical halver suffix transport. This precise condition
allows safe redirection of the terminal, without accidentally executing
an old frozen local terminal as a live state.

## E1374.2. Actual fixed cyclic table, arbitrary number of passes

`CyclicHalve.lean` constructs a **single fixed legal native search code**
with 18 live states and 648 rows, comprising both previous orientation
specific joined tables. For each orientation, local states 0..8 relocate
to its block; local YES state 9 redirects to the opposite live block's
entry (either state 0 or 9), and local NO state 10 (meaning the unary
counter is already length 0 or 1) redirects to genuine combined YES
state 18. The relocation preserves each physical action exactly.
`actual_rule` proves that the actual index into the concatenated physical
row table selects the relocated original row. `step_reloc` and
`iter_reloc` prove actual native step and trajectory simulation up to
the strict live prefix, including the redirected last transition.

Define t(0)=t(1)=4 and t(n)=2n+8+t(floor(n/2)) for n>=2. For any legal
external cursor h and T>=max(2,n+1), starting at either physical
orientation in its origin-marked counter configuration, `run`, `live`,
and `first` prove that the actual unique trajectory reaches its first
terminal after exactly t(n) transitions. The active orientation at exit
is recursively flipped once per positive pass. The active register is
0 for n=0 and 1 for every n>0 (`finalN_exact`), the other register is
empty, both heads are zero, external cursor unchanged, and output still
empty. `time_bound` proves t(n)<=12n+4. This is not a variable length
unrolling or meta-level sequence of separately initialized machines:
the fixed table cycles through two shared physical blocks and its
actual branch controls decide the number of passes.

## E1374.3. True original header to complete cyclic trajectory

`HeaderCycleLink.lean` uses E1357's real raw-descriptor loader and now
links it to the entire fixed cycle. The 21-live-state, 756-row table is
legal and native parser-certified. On raw payload `1^q0 ++ D`, from
its true original `initial` configuration, header exit reaches the
actual first cyclic block with n=q+1 and empty opposite counter, both
origin markers present. `ready_inv` comes from the actual header run.
`run` proves a single linked execution ends (combined YES state 21)
with active register 1 and empty other register, cursor q+2, complete
physically specified tapes and heads, empty output, in

    elapsed(q) = 2q+3 + t(q+1) <= 14q+19

transitions at capacity T>=q+2. Raw body D remains untouched. The cyclic
submachine has strict-first-terminal theorem; this final linked module
establishes exact endpoint and duration, not yet an independently
formulated linked strict-first-terminal theorem.

## E1374.4. Important remaining gap

This closes the **fixed actual repeated control** portion of the prior
width driver. It does *not* yet output binary width, or count its positive
passes on output tape or work register. E1349's mathematical `rounds_exact`
proves the number of positive passes equals floor(log2 n); an additional
output-preserving simulation lemma and append-on-positive relocation
would enable one actual true output bit per pass plus the initial 1.
Need further conversion to row width and mode, physical q+2 descriptor
header, 72 flag rows and marked framing. Do not treat the physically
complete halving control as a full variable serializer/WRep theorem,
or evidence for unrestricted PV1 nonprovability.

## Replay

Lean 4.26.0, using E1357 Std-only clean dependency closure and freshly
compiled E1365 ThresholdLink. PassLive, CyclicHalve compiled locally;
HeaderCycleLink freshly checked. All principal axiom probes in logs report
ordinary Lean kernel axioms only, no sorryAx. Eight actual full cyclic
controls and four full raw-header cyclic controls passed. No Mathlib,
no generic WRep import, no commits, no pushes.
