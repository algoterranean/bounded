# Z417 — exact width-two reset-parity trace reconstruction (Lean)

**Status: Lean-checked finite envelope closure and E405 width-two
recovery formula.** No claim of parity totality in V⁰, native table
mechanization, or any new full-system nonproof.

For a finite supplied closed envelope through time (t), let the
present slot be a bit (a_i), and let the locally supplied map
(f_i:{0,1}	o{0,1}) determine its successor. Each bit map is
either constant or, in the nonconstant case, identity/swap. Define
(s_i=1) iff (f_i(0)=1) and (f_i(1)=0). Let (P_i) be
the supplied parity of the swap bits before time (i), with
(P_0=0) and (P_{i+1}=P_ioplus s_i). Let (r(i)) be the maximum
boundary (rle i) which is zero or whose preceding map (f_{r-1})
is constant. Set (v_r=a_0) for (r=0) and (v_r=f_{r-1}(0))
otherwise. The E405 recovery formula
[
a_i=v_{r(i)}oplus P_ioplus P_{r(i)}
]
is implemented and verified, not supplied as a path hypothesis.

In `proofs/WidthTwoEnvelope.lean`:

- `constant_action` and `nonconstant_action` exhaust the four
  possible Boolean maps and prove the exact constant or XOR action.
- `lastReset` computes the most recent reset boundary. It is proved
  bounded, marked, and to have no later constant before time (i).
  `lastReset_greatest` and `bounded_max_unique` prove this
  description coincides exactly with the bounded-maximum selection
  used in E405's weak-base paper argument. No recurrence path selector
  is assumed to exist in that base.
- `selected_initial` and `selected_step` prove the formula has the
  correct initial slot and every actual successor. At a constant,
  the latest-reset boundary advances and parity cancels. Otherwise
  it stays fixed and the new swap bit toggles precisely as needed.
- The `Envelope` structure is a finite supplied configuration table
  with supplied destination maps, marked initial slot, and locally
  checked deterministic closure. For *any* slot type (not just bits),
  `trace_in_envelope` proves by induction over a rival supplied trace
  that each row lies in some envelope slot. The theorem
  `rejecting_envelope_excludes_success` therefore excludes every
  rival successful supplied trace whenever all final slots fail,
  without constructing a missing trace or requiring parity.
- The finite `ParityTable` requires the local prefix-parity checks.
  `parity_reads_in_range` proves both parity operands of the formula
  lie within its supplied rows. `reconstruct` builds the actual
  finite `CappedTrace.Trace` by copying the selected envelope slots
  and proves the genuine initialization and every deterministic local
  transition. `recover_failure` derives an actual failed supplied
  trace from the rejecting width-two envelope and parity certificate.

This separates two different strengths of E405: arbitrary-width
closure contradicts a rival accepted trace using supplied data only;
width-two actual reconstruction additionally requires the parity table.
The theorem does not produce a parity table from arbitrary input inside
V⁰. The intended V⁰(2) formalization must still encode bounded slot
maps, implement bounded maximum and prefix parity in the old
two-sorted language, copy the native finite configuration serialization,
and prove the native local-step predicates. No general Good-trace
totality, pure-negative independence, or arbitrary-width recovery
has been established.

Checked Lean 4.26.0 / Std, importing Z401:
```sh
mkdir -p /tmp/atg-lean417
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean417/CappedTrace.olean research/atg/proofs/CappedTrace.lean
LEAN_PATH=/tmp/atg-lean417 "$L" research/atg/proofs/WidthTwoEnvelope.lean
```
Exit 0. `bounded_max_unique`, `lastReset_latest`,
`rejecting_envelope_excludes_success` and `recover_failure`
report `[propext, Quot.sound]`. No sorry/custom axioms.
