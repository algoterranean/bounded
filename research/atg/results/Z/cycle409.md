# Z409 — finite rectangular checkpoint projection for D400

**Status: Lean-checked schedule arithmetic and supplied-trace projection.**
This is a concrete functional bridge for the D400 clock schedule, not a
formalized native machine compiler or a V⁰ proof of its row invariants.

D400 fixes (N=n+2), preamble (S=2N+3), round length (L=2N+2),
and stop (S+NL). Each of the (N) rounds consists of (N) active
source updates followed by (N+2) reset updates, during which the
original fields and captured output remain frozen. The old checkpoint
for (h>0) is
[
c(h)=S+lfloor(h-1)/Nfloor L+((h-1)mod N+1),
quad c(0)=S.
]

`proofs/CheckpointProjection.lean` verifies this schedule and its
finite old-trace projection:

- `checkpoint_decomp` checks the quotient/remainder representation
  (h=iN+j) with (i<N,1le jle N) for (0<hle N^2).
  `checkpoint_in_range` and `round_access_bounds` prove every
  checkpoint and update access is within the supplied physical prefix.
- `active_block` derives the next original-state recurrence by
  induction over the active rows, from one-update equations.
  `reset_block` propagates actual equality over every reset row;
  no end-of-round consistency hypothesis is assumed.
- `round_start` combines both inductions, including the last reset.
  `checkpoint_correct` proves every original-step checkpoint matches
  the corresponding deterministic reference recurrence.
- `projectTrace` constructs an actual finite `CappedTrace.Trace`
  through (N^2) by reading the supplied physical checkpoints. The
  independently defined reference recurrence is used solely in the
  correctness proof; it is *not* returned as a replacement trace.
  The table has indices (operatorname{Fin}(N^2+1)), with its
  initial row and every local transition verified.
- `stop_equals_projected` proves the final extracted configuration
  equals the old fields at the actual stop, since the last reset
  stutters.
- `decision_error_projects` additionally formalizes the logical
  composition with the supplied verdict (YES, NO, timeout).
  Under the explicit hypotheses that timeout is impossible, YES iff
  old success at stop, and that old success implies the input's actual
  positivity, any supplied decision error yields positivity and the
  extracted failed old (N^2)-trace. It rules out a timeout and false
  YES before transferring false NO. The verifier conditions are
  hypotheses about the supplied run, not established here.

The physical table is an indexed finite prefix through the stop. The
projection type can encompass the complete old state, tape and head
fields plus the captured append string. Hypotheses on the one-step
active/reset projected equations express D400's real implementation
invariants. A native-model mechanization would still have to prove
them from the compiled 972-row transition table, preamble and clocks,
static coding validation, actual decoding of captured output, and
native verification/halting through the larger decision clock.
Likewise quotient/remainder and finite serialization in V⁰ remain
separate paper obligations. This verifies a substantive finite
checkpoint lemma used there; it neither creates a missing trace nor
proves a decision-search transfer for arbitrary machines/formulas or
independence in TV⁰/PV₁.

Checked Lean 4.26.0 / Std, importing Z401:
```sh
mkdir -p /tmp/atg-lean409
L=$PWD/pnp-tools/elan/toolchains/leanprover--lean4---v4.26.0/bin/lean
"$L" -o /tmp/atg-lean409/CappedTrace.olean research/atg/proofs/CappedTrace.lean
LEAN_PATH=/tmp/atg-lean409 "$L" research/atg/proofs/CheckpointProjection.lean
```
Exit 0. All of `checkpoint_in_range`, `projectTrace`,
`stop_equals_projected`, and `decision_error_projects` report
`[propext, Quot.sound]`. No sorry/custom axioms.
