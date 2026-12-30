# E1357 — Raw descriptor origin-safe counter and genuine first halving link

## E1357.1. Actual state-count header extraction

In the pinned native parser, the unmarked payload is exactly
`replicate H.q true ++ false :: bodyBits .search H.q H.rows` (see
`PaperIILoader.markedCode`); the outer `mark` is distinct. The fresh
`OriginalHeader.lean` runs a legal **three-live-state, 108-row** original
native search table on `1^q 0 ++ D`, at the genuine `initial` configuration.
The first tick writes physical origin marker 2 on each work tape and
moves the external input and source work head right. Each of q true input
bits writes one physical work-trit 1. The false input delimiter writes
one **additional** physical 1, advances to the first body bit, and moves
left. It then rewinds source to its origin. Destination marker is preserved
throughout, with zero unary cells. `loader_run`, `loader_live`, and
`loader_first` prove:

* if capacity T >= q+1, precisely `2q+3` transitions reach its first live
  exit (terminal state 3), both work heads zero, source register `q+1`,
  destination register zero, input head `q+2`, no output;
* this is a physical layout with all tape cells specified, not an asserted
  counter relation; body D is arbitrary and is not read or replaced;
* `raw_descriptor_run` instantiates D with actual native serialized rows
  for any Code H. It consumes the raw payload, not the still-marked outer
  wire; the separate framing/unmark interface remains distinct.

The q=0 boundary and legal positive q cases are verified by formulas and
actual native execution controls. The machine does not assert that the
original descriptor H is legal; its only task here is header consumption.

## E1357.2. Actual one-machine header-to-halving link

`HeaderHalveLink.lean` uses the E1341 proven search branch transport with
E1349's actual physical unary halver. The header YES is redirected to the
halver entry. The old header NO exits to combined NO. The resulting table
has seven live states (252 rows) and is legal and parser-certified. The
real combined execution from `initial` reaches the genuine shifted halver
entry after `2q+3` ticks. `ready_inv` derives the physical invariant for
that entry from the actual previous raw-input execution, not from an
external initialization assumption. For capacity T >= q+2, `run` proves
that after exactly

    (2q+3) + (2(q+1)+4) = 4q+9

actual transitions, the sole combined trajectory has work tape 0 with
origin marker and zero unary cells, work tape 1 with origin marker and
`floor((q+1)/2)` unary cells; both heads zero, same body cursor q+2, empty
output, and combined YES state 7. All fields are specified by `cfg`.
One destructive pass is unconditional even for q=0; this is **not yet**
a variable repeated-width driver. The standalone header first-terminal
exactness is new; the combined theorem checks exact endpoint, not a
separately formulated strict-first-terminal theorem for the linked path.

## E1357.3. Scope and remaining work

The real raw header-to-width-register interface is now closed through
its first physical half pass. This removes the previous hypothetical
preloading of the q+1 register. However, the final width (including the
initial +1), actual stopping test n<=1, alternation controller, mode
width(q+2)-width(q), original row width + action-bit adjustment, q+2
header emission, 72 appended flag rows and outer marked-payload framing
still need an integrated implementation. In particular, blindly
halving one more time after n<=1 would undercount width; this source
only establishes the first unconditional physical half transition.
No generic WRep variable serializer, native interpreter, EF
nonproof or PV1 independence theorem follows from this module.

## Replay

Lean 4.26.0; fresh clean dependency replay using E1333 script into an
empty build directory, 29 modules in 110.7s, then E1341 WidthRegister,
WidthBodyLink, E1349 UnaryHalve, and these two files. Dependency and
fresh source logs retained. 21 new named theorems (16+5), eight
principal axiom probes showing only `propext`, `Classical.choice`,
`Quot.sound` as applicable, no sorryAx. Nine actual native execution
controls passed (5 header incl. earlier-live, 4 combined exact endpoint).
No Mathlib or heavy WRep imports. Source and log hashes in SHA256SUMS.
