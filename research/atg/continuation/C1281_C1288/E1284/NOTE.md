# E1284 — Exact native deadline/timeout and canonical-terminal record adapter

This cycle extends E1276's actual positive candidate generator and record
pipeline at the precise boundary between an actual chronological trace
and a terminal decision certificate. All new theorems in
`CanonicalDeadline.lean` were freshly replayed in Lean 4.26.0 against
actual pinned native transition definitions. The E1276 larger
variable-code WRep composite remains recorded as a source-level draft,
not retroactively replayed by this cycle.

## E1284.1 — Exact horizon-independent first terminal

Let `A` be any legal actual native decision code, `F` the raw input,
and `B` the explicit unary tape horizon. Write `runAt A F B i` for
the actual original machine configuration after `i` transitions from
the true horizon-`B` initial state. Write `records A F t` for the
actual chronological rows from the smaller horizon-`t` initial state.
Then, for every natural `t`:

```text
firstAt A F B = some t
    iff
t <= B and firstTerminalRows .decision A F t (records A F t).
```

This is not tautological: the left side is measured in the larger
original physical tape rectangle, whereas the right-hand rows are
canonical smaller-horizon rows. Pinned padding theorems show that
increasing the work-tape length only introduces inaccessible blank
cells until after the shorter horizon. Each actual state coordinate is
unchanged; the original smaller tape sequence is reconstructed from the
true smaller origin. Legal code ensures its initial state is live;
actual row invariants bound the final state to the two true terminal
labels, not an arbitrary label. The theorem is
`firstAt_exact_own_horizon` and is checked using exact
`horizon_state`, `prefix_index`, `origin_live` and
`terminal_stays`.

## E1284.2 — Timeout is not a NO answer, even with a valid packed trace

The native machine's terminal state freezes. Hence

```text
firstAt A F B = none iff (runAt A F B B).state < A.q.
```

The existing canonical bounded-time convention maps timeout to the
number zero. On legal decision code it is therefore possible on
timeout to output a formally valid packed canonical trace of the
initial configuration at time zero, **despite having no genuine
terminal certificate**. The actual native checker is a checker of
chronology and physical encoding; it is not a terminality checker.
The verified theorem `timeout_trace_not_term` proves jointly:

1. the canonical bounded time is exactly zero;
2. the original `checkPackedTrace` still accepts the time-zero trace;
3. for every proposed degree, no clock witness can make that
   trace into `PaperI.Native.Term` (which requires positive time,
   live strict prefix, and real endpoint).

This is a substantive interface warning for E1276: its
time-and-crop output cannot be treated as a conventional SAT decision
without an explicit terminal and resource gate.

## E1284.3 — Exact externally declared degree plus original terminal records

The new `cutEvent` function accepts the actual first-terminal option
only if the supplied ordinary degree `d` is positive and the actual
time `t` is at most `(|F|+2)^d`. It rejects otherwise:

```text
cutEvent A F B d = some t
    iff
t <= B and exists W, Term A F d t (records A F t) W.
```

This is `cutEvent_exact`, which uses the existing actual
`term_clock_exact` theorem, not a proposed semantics for a clock
certificate. It certifies membership under the inclusive native
clock, including at its equality endpoint.

The checked `cutEvent_records` constructs both official packed
certificates: `checkPackedTrace` accepts the chronological rows and
`checkPackedClock` accepts `clockWord` using the existing exact
capped integer recursion. The final state of the shorter canonical
record equals the terminal state in the original larger-horizon run,
since terminal configurations freeze and the physical prefix is
unchanged by padding. Thus the actual accepting/rejecting label is
preserved across both the cutoff and crop.

The clock checker remains exact without any appeal to an unbounded
power enumeration. `cutEvent` is a mathematical filter expressed
with a power comparison; a native implementation must use the capped
clock recurrence rather than materializing the potentially huge
uncapped value. `clockWord` uses the pinned capped recurrence and
one-hot rows of width `t+1`, exactly the existing certificate.

## E1284.4 — Three-way verdict adapter

`cutVerdict A F B d` takes the accepted event and returns:

* `some true` for the genuine canonical YES endpoint;
* `some false` for the genuine canonical NO endpoint;
* `none` when there is no admissible terminal certificate within
  both horizon and declared degree (including zero degree).

The theorem `cutVerdict_exact` proves both directions between
`some b` and an actual canonical `Term` certificate with terminal
state exactly `A.q` or `A.q+1`, corresponding to `b`. The
comparison is with the original large-horizon native state; the
small-horizon canonical state is proved to agree. The supporting
theorem `cutVerdict_none_iff` proves that absence of a decision is
precisely absence of an admissible cutoff event. Nothing in this
adapter infers global SAT correctness from a terminal label.

Eight concrete original native decision-row controls were executed
with Lean's evaluator and checked by native_decide. They cover
horizon zero, strict timeout, terminal exactly at horizon, both
accept/reject states, future frozen rows, physically available
execution that exceeds the declared power, and declared degree zero.
All passed. Eight principal theorem axiom probes reported only
propext/Classical.choice/Quot.sound where needed, never sorryAx.

## E1284.5 — Integration audit and remaining source compilation step

For the E1276 positive controller `A=DynamicPositive.code H x`,
`DynamicPositive.positive_compilation` already proves the actual
true-origin candidate trajectory with final verifier label and
elapsed upper bound. If its source run terminates at time `t_s`,
then sufficient horizon is the pinned bound
`4*t_s+7+(1+|F|*(t_s+2)+t_s+|F|+4)`.
The checked E1276 `first_from_actual_prefix` obtains the exact
first-terminal time of that trajectory; E1284 above converts it to
the actual canonical smaller record and true native clock witness
only under the declared external bound. Thus source-generation,
candidate verdict, exact terminal time, and official certificates
are linked at the original *decision* code's own actual
configuration, not an interpreter trajectory. Under timeout or
over-degree neither NO nor an arbitrary output assignment may be
manufactured.

For producing the verdict as a new WRep routine from the full words
already constructed in E1276, the pinned source has the relevant
building blocks:

- `PaperIICanonicalTimeNative.terminal_canonical`, together with
  `terminalAt_rep` and `lastInput_rep`, recognizes genuine
  terminality from the actual bounded full record.
- `PCMTraceFirstState.terminalAt` has the accept-only Boolean
  parameter, and `terminal_exact` identifies the decoded actual
  state. Use both terminal and acceptance bits; do not use just the
  accepting bit, which is false both on NO and timeout.
- `CanonicalClockNative.clockInput_exact` feeds the actual record's
  recovered time and literal unary degree to the original
  `clock_from_formed_recursion`; the exact final capped value equals
  recovered time if and only if the declared bound holds. The existing
  `SourceCNComplete.recursion_native` supplies its formed recursion.
- The actual native clock validation kernel also exists as
  `PCMFullClockNative.clockCheck_native` with
  `PCMFullClockAggregate.clockCheck_exact`, on its own certificate
  wire. The conversion from E1276 output to that exact wire, and the
  combined status-emitting WRep machine, have **not** been freshly
  compiled here. They remain a concrete next integration target.

We did not replace the pinned DynamicVerifier, positive source
controller, variable-code evaluator, or canonical crop/clock
producers. We proved a direct adapter using their exact native
transition semantics and literal `Term` predicate. This does not
establish uniform bounds for an arbitrary external source program,
nor a solver/certificate for all SAT instances, nor a new
independence result in PV1.

## Reproduction

`CanonicalDeadline.lean` imports E1276's freshly checked
`FirstTerminalNative` (itself importing pinned `PaperIILoader`
and `PaperI`). The foundational padding proof and first-terminal
existence lemma are copied from the pinned
`PaperIIFairProducer` and `PaperIISourceModel`; the original
clockWord_valid proof is copied from `PaperIICanonicalRecords`.
This avoids a heavy prerequisite rebuild while retaining actual
native configuration and packed record definitions. Fresh
`dependency.log` and `lean.log` are supplied. No remote change.
