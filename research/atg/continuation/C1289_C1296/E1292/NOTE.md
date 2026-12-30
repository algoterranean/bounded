# E1292 — Capped native interpreter and accepted-source contract

All new declarations in `CappedSourceResult.lean` are freshly elaborated
with Lean 4.26.0. They use the actual pinned native search/decision
configuration, transition tables, first-terminal conditions and
clock certificate through E1276/E1284. No new metatheoretical
independence claim is made.

## E1292.1 — No need to simulate past the declared clock

For an arbitrary legal decision code A, raw input F, physical unary
horizons L <= B and degree d, E1284 gives the exact original event
predicate. The new `cutEvent_lower_iff` proves:

```text
cutEvent A F L d = some t
 iff cutEvent A F B d = some t and t <= L.
```

In particular let P = (|F|+2)^d, the original inclusive deadline.
Then `cutEvent_cap` proves equality of the two result options when
reducing B to min(B,P). The companion `cutVerdict_cap` proves exactly
the same for the three-way verdict (YES, NO, no admissible terminal).
Proof uses the original canonical Term certificate at each horizon;
a successful event t is within both B and P. The actual endpoint
states agree by E1284's canonical-record theorem, so verdict equality
is not inferred merely from the time values.

The new `capHorizon` uses the actual pinned capped recurrence
`PaperI.capped (F.length+2) B d`, with a zero-horizon guard. It never
constructs a huge uncapped power. Checked `capHorizon_exact` proves
it equals min(B,P), and `capHorizon_le` gives its upper bound B. The
combined `cutVerdict_recurrence` establishes exactly the same
original verdict when the pre-simulation horizon is this capped
recurrence. Note the zero-horizon guard is essential, because the
pinned capped recurrence starts at 1 even for zero cap when degree
is zero. This is a mathematical adapter to the existing native
formed-recursion compiler, not a fresh WRep machine.

## E1292.2 — Actual source output is optional, not a default empty assignment

The previous positive native controller (pinned
`DynamicPositive.positive_compilation`) verifies whatever actual
source output z.output appears at a completed native source terminal.
It accepts genuine witnesses regardless of whether the originating
search program accepted or rejected. This is sufficient for that
controller's witness-validity semantics, but it is not equivalent to
a source-success contract. In particular if rejecting or interrupted
source executions can write an output that looks like an assignment,
those outputs must not silently be mistaken for accepted source
results in a different interface.

The new semantic `sourceResult H x B` returns the actual optional
raw search output at the original true origin and explicit physical
horizon B:

- some a precisely if the source is in its real accepting state q,
  whose actual accumulated output is a;
- none if its state is live (timeout) or rejecting q+1.

`source_first_own` proves exact first-terminal equivalence between
the larger source horizon and its own canonical smaller-horizon
search rows, adapting the E1284 original-decision result to the
actual two-work-tape **search** model. The checked
`sourceResult_exact` proves

```text
sourceResult H x B = some a iff there exists t <= B such that
  firstTerminalRows .search H x t (sourceRows H x t)
  and actual final state = H.q
  and actual final raw output = a.
```

Here H is a legal native search code; rows originate from the
physical shorter horizon, not merely fabricated metadata. The
output is transported exactly because actual padding only appends
unused work cells, and a real terminal configuration is frozen.
`sourceResult_persists` proves accepted result equality at every
larger horizon, without any global stopping assumption for all inputs.

`acceptedCandidate_exact` applies any supplied verifier predicate
to the accepted raw word option: some b exactly when a real accepting
source computation produced a and the verifier on that a returns b.
The actual source part is verified; the verifier function parameter
is mathematical, not asserted implementable or a newly compiled
SAT verifier. In the actual SAT case use the already pinned
`DynamicLCC.rawV` / `DynamicVerifier.runtime_verifies` when the
raw/source and time interfaces agree. This is a stricter optional
source-success contract, not a finding that the earlier positive
verifier was unsound.

## E1292.3 — What is already represented, and a precise remaining step

The old project has a deterministic **descriptor normalization**
route independently of the E1276 draft:

- `PaperIIPCMSourceNormalization.normalizedSpec_run` gives actual
  accepted source endpoint by `(|F|+2)^(2*(e+1)+14)` for a fixed
  clocked routine of degree parameter e. Its raw output equals
  the pinned `searchValue`, including the old default.
- `sourceOf_value` maps malformed descriptors to genuine empty
  routine, and valid descriptors to the timed normalized source;
  `rawSource_value` drops one last bit of the old output, rather
  than preserving an optional success flag. Thus the old rawSource
  cannot be assumed to retain the distinction between rejected,
  timed out, and accepted empty raw witness made in E1292.
- `ControllerSourceAtFinish.sourceCode_rep/sourceCode_exact`
  gives variable native serialization once `PreExact` is supplied.
  `ControllerPreCompose1068.compile_exact` reduces PreExact to
  exact timed-simulator, clock-wrapper and search-wrapper
  serializers. It does not discharge those premises by itself.
- The E1276 actual positive compiler `pos_rep/pos_exact` is
  independent of this normalization; it composes an arbitrary
  legal represented search H and literal x into actual decision
  code. E1276 original-record output, E1284 canonical degree
  gate, and E1292 accepted source option give the exact semantic
  contract for a source-status-aware wrapper. A physical wrapper
  that exports the source acceptance tag alongside its raw
  candidate, before verifier dispatch, still needs compilation,
  not just a use of rawSource_value or the E1276 WRep draft.
- The E1284 pinned native capped clock formed code can represent
  the cap recurrence over explicit unary B and degree; a zero
  cap branch is now mathematically handled. The actual
  status-emitting variable compiler and full source stack are
  not fresh-replayed in this cycle.

Thus the concrete next step is to choose whether the original
failure-matrix route needs mere genuine-witness validation (then
the old positive controller already provides the right semantics),
or requires true acceptance provenance (then preserve the option tag
through the normalized output buffer and release it to the actual
positive verifier only on accepted source). Do not replace the former
with the latter without checking the extracted refuter's exact
matrix or claiming the optional source contract alone yields
a proof of independence.

## E1292.4 — Replay and controls

Fresh Lean 4.26.0 checks all theorem declarations with no sorryAx.
Eleven printed axiom probes are limited to propext, Classical.choice
and Quot.sound. There are ten concrete native controls: real search
table generates true bits, rejecting table generates identical bits
but returns none; short timeout returns none; accepted empty
raw output returns some []; accepted output persists at longer
horizon; verifier always returning true does not turn rejection into
success; genuine empty output can be accepted; capped recurrence
works at degree zero with positive/zero physical cap and at degree
1000 without uncapped power. A supporting theorem proves the original
test search tables are legal when their state/action bounds hold.

Reproduce by compiling E1276 FirstTerminalNative.lean then E1284
CanonicalDeadline.lean into a local Lean path alongside the pinned
PaperI/PaperIILoader oleans, then replay CappedSourceResult.lean.
See dependency.log and lean.log. No remote changes.
