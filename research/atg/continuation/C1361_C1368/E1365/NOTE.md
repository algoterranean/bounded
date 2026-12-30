# E1365 — Physical alternating-halver stopping decision and linked pass

## E1365.1. The native stopping rule is constant time

E1349 proved real destructive physical halving in each orientation;
E1357 established a genuine raw-descriptor header origin and one
unconditional pass. The variable-width driver must **not** halve a
register of length 0 or 1: the required mathematical count starts at
one and increments only for successive `n>=2` passes of `rounds n`.

`ThresholdNative.lean` defines two actual original search tables
(orientation `mir`, five live states, 180 rows each). Starting from
origin-marked source counter n and empty marked destination, they move
only the active source head right twice, inspect its second cell,
and move it left twice. The external input cursor is held, the other
tape head stays at origin, every work trit is rewritten unchanged,
and no output is appended. `run`, `first`, and `yes_exact` prove
for T>=2 and h<=|F|+1:

* initial and final physical configuration agree on both complete
  work tapes and heads, external input cursor and output;
* exactly four actual transitions, strict first terminal therein,
  YES state 5 iff n>=2 and NO state 6 otherwise;
* the condition is independent of the raw input body F, and of the
  orientation. `orient_step` establishes actual scanned trit and
  physical write/move swapping, not just renaming states.

This is a necessary driver component and handles the boundary n=0,1,
including empty or one-symbol counter and capacity T=2. For physically
representing *all* n unary cells use the additional n<=T condition;
the threshold proof itself requires only access to the first two cells.

## E1365.2. Genuine conditional source link

`ThresholdLink.lean` defines actual nine-live-state (324-row) linked
native tables for both source orientations; legal/register-compatible
input is explicitly assumed through the source configuration invariant
`Inv .search (some threshold) F T i c`, not silently hypothesized to
come from a raw header. E1357's genuine header-ready configuration is
one route to supply it. Using the E1341 exact branch transport,
`threshold_link` proves that the old YES state is the *actual* physical
halver entry (combined state 5), and the old NO state redirects to
combined NO (state 10); all other fields remain unchanged.

`positive`: for n>=2, physical T>=n+1, the actual single linked
trace ends at combined YES (state 9) after exactly

    4 + (2n+4) = 2n+8 transitions.

It clears the original source unary cells and leaves floor(n/2) unary
cells in the formerly empty destination, which is now the active
source for the opposite orientation. Both origin markers and heads
are preserved, input cursor and output unchanged. The generic
`actual_halve` uses the already verified direct and mirror physical
routines; `ready_inv` transports the existing valid configuration to the
genuine suffix entry. `negative`: for n<2, T>=2, the actual linked
trace exits NO after exactly four ticks, leaving both counters
unchanged. Endpoints are exact; separate strict first-terminal of the
linked path is not asserted by these two theorems (the standalone four
tick threshold has this stronger proof).

## E1365.3. Scope and driver next steps

This makes continuation depend on actual unary tape data, not a
meta-level choice of halving count, and returns the exact opposite
physical register layout needed for cycling. It does **not** yet
prove one fixed cyclic table executing arbitrarily many passes. That
requires a redirection of the linked pass YES to the opposite live
threshold block, and redirecting threshold NO to the common finished
width branch; the old combined table here has terminal YES/NO. Width
accumulation initially +1 and thereafter +1 per actual positive path
also remains necessary, as do output preservation through the halving
component and conversion to the row-width and mode registers. The
current code appends **no** width bits. Do not conflate the fresh
component with complete variable marked-code WRep, general native
interpreter, or an object-theory nonproof.

## Lean replay

Lean 4.26.0, local E1357 Std-only rebuilt closure (`e1357-build`),
E1349 UnaryHalve and E1341 WidthBodyLink already fresh-checked there.
`ThresholdNative.lean` compiled into `.olean`, and `ThresholdLink.lean`
checked freshly against it. Principal axiom probes in both logs show
only ordinary Lean kernel axioms, no sorryAx. Sixteen native execution
controls (8 threshold exact first-terminal, 8 genuine linked positive/
negative endpoints), both orientations, all passed. Source/log/hash
artifacts recorded; no Mathlib, remote access, commits, or pushes.
