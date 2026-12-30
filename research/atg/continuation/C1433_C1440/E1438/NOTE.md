# E1438 — Silent native width/mode prep and actual q+2 widened header output

## E1438.1. Generic actual native output erasure

`SilentProjection.lean` defines a source code transformation on any
legal original native search table. Each actual row retains its original
destination, both work writes, input movement, and both work movements;
append action slot5 alone becomes zero (the explicit six-action row is
rebuilt from the exact original first five `getD` fields). Generic
`legal` proves every transformed row legal and `parse` exact native
parser identity. The theorem does not depend on a finite numerical
check of the 3096-row E1430 table. `rule_map`, `apply_map`, `step_map`,
`iter_map`, and `true_origin` establish exact same actual physical
trajectory, state labels, work cells/heads and input cursor, with output
field empty at every step. The native source never reads its append-only
output; therefore this is a genuine generic source projection, not an
external output reset. All ordinary source legality and configuration
invariants appear explicitly. Terminal freezing is included.

Instantiated on E1430's 86-state integrated true-origin width/mode source,
`prep_run`, `prep_live`, `prep_first` prove the exact physical width and
mode register arrangement, input cursor q+2, heads origin, timing and
first terminal unchanged, but actual output now empty. Previous cursor
staging moves were already explicit native input actions, so no claimed
need to read the suppressed output. This closes the prior output-prefix
contamination gap for actual descriptor emission.

## E1438.2. Actual widened raw descriptor header emitter

`EmitHeader.lean` defines a legal four-live-state original native search
table (144 rows), preserving both full physical work tapes and both
origin heads, and accepting arbitrary existing output prefix. From the
original body cursor q+2 on raw old payload `1^q0 ++ D`, it moves input
left to physical origin, then right to first header bit. Every one of
the q raw true header bits is copied to output. The false delimiter
advances to the original body cursor and appends one additional true
bit. A following live state appends the second additional true bit,
and one final state appends false delimiter. Exact `run` proves

    original output prefix ++ 1^(q+2) 0

with input cursor q+2, identical work tape cells and origin heads, in
exactly `2q+6` actual transitions. All output actions and raw header
symbol lookups are verified against the actual native table. It does not
rewrite input, derive a new external word, or require the mode selection
for the header: the added flag states always increase state count by 2.

## E1438.3. Actual single fixed true-origin widened header source

`WidenHeaderLink.lean` combines the 86-state silent width/mode prep and
four-state emitter by actual native branch redirection. The resulting
**90-live-state, 3240-row** original native search table is legal and
parser-certified. For every q>0, arbitrary raw old suffix D, and capacity
T>=q+2, one trajectory from the actual `initial` configuration ends at
terminal90 with exact output `1^(q+2)0` (and **no** preceding unary-width
bits), both original work registers retained: unary old width(q) and
opposite auxiliary mode flag, both work heads origin, original raw body
cursor q+2. The actual ready physical invariant is derived for the
emitter and the old terminal redirected to its live entry, not reset.
The exact elapsed is prior prep elapsed plus 2q+6, bounded by

    q*(2*w+4)+19*q+8*w+51   where w=width(q).

Eight actual full true-origin native controls pass for q=1,2,3,5,6,7,8,14
including both mode values. `HeaderLive.lean` establishes strict live
prefix of the emitter and of the entire actual source, hence exact
first terminal of the 90-state table at the claimed elapsed, for any
horizon at least that elapsed. This is the source interface needed for
actual subsequent row-body linking.

## E1438.4. Scope and remaining work

Actual raw q+2 descriptor **header emission** is now complete, after
silent true-origin width/mode preparation. Row body and flag tail are
still absent; output is exactly the header, not a complete transformed
descriptor. Next add 12 fixed action-bit cells to physical old width
register (`rowWidth search q = width q+12`) while preserving or reading
aux mode; then use actual row-body pad-copy (E1333/E1341 proof) with the
 correct orientation and mode, without external input swapping or
prefix reset. E1333 originally assumes blank second work tape, whereas
current auxiliary tape has marker2 at origin and mode trit at cell1;
need adapt actual body copy to hold/ignore this tape or physically clear
it after mode-dependent dispatch. Capacity must account for width+12,
which for small q exceeds q+2; future full stage likely T>=max(q+2,w+13)
or stronger explicit bound. Append 72 new flag rows with actual widened
destination and outer marked framing. Full variable WRep, native
interpreter and object-theory nonproof/independence remain separate.

## Replay

Lean 4.26.0 against E1422 rebuilt and E1430 freshly checked chain.
SilentProjection, EmitHeader and WidenHeaderLink freshly compiled to
`.olean`; HeaderLive freshly checked. Principal probes ordinary Lean
axioms only (`propext`, `Classical.choice`, `Quot.sound`), no sorryAx or
compiler trust. Eight full actual source controls passed. `replay.sh`
extends the E1430 exact source build order; it was written from actual
successful source checks, not rerun into a second new empty directory.
No Mathlib, commits, remote changes or pushes.
