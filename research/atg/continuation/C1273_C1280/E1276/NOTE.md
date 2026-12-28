# E1276 — Native variable positive-candidate compiler and exact original records

## E1276.1 — Existing actual variable-code serialization closes a previously misidentified gap

The pinned code already supplies a more general bridge than the fixed
literal E1268 pair builder. Let (H) be any **legal native two-work-tape
search code**, let (x) be an arbitrary literal virtual input, and let
(F) be a raw CNF bit string. Define (A(H,x)) to be the actual
`DynamicPositive.code H x`. This is the normalized actual search
controller followed by the constant actual dynamic SAT verifier, not a
machine with the output hardcoded. It uses the physical original raw
external formula (F), with the source routine running on virtual (x).

* `PaperIIControllerNormalizeTable1067.serialize_rep` is a genuine WRep
  serializer, and `serialize_exact` maps the actual encoded arbitrary
  legal search code and literal virtual input to the exact marked
  decision table of `NormalizedSearch.code H x`. In particular, this is
  not merely a family indexed by a meta-level code parameter.
* `PaperIIControllerStageCompile1067.pos_rep` and `pos_exact` compose
  precisely that variable table with the constant
  `DynamicVerifier.code` through the actual native serialized branch
  linker. It yields `markedCode .decision (DynamicPositive.code H x)`.
  Neither (F) nor the assignment occurs in the emitted table.
* `PaperIIDynamicPositive.positive_compilation` proves an actual native
  run from the original decision-machine initial configuration, whenever
  the source run reaches a terminal and the source time (t<B). The
  endpoint is a check-ready original terminal, with acceptance exactly
  `RawParser.verify (mark F) (mark z.output)`, where (z) is the native
  source endpoint. The bound is
  $$
     4t+7+1+|F|(t+2)+t+|F|+4.
  $$
  Actual source output length at most (t) follows from the source
  invariant. The verifier theorem itself is
  `PaperIIDynamicVerifier.runtime_verifies`; its final layout is
  checked by `terminal_layout`.
* `DynamicPositive.code_q` gives exact live-state count
  $$
      H.q(|x|+2)+6+\operatorname{DynamicVerifier.Q}.
  $$
  The variable emitted table is thus polynomial size in the legal
  serialized source and literal input.

The source endpoint need not be a source YES endpoint for the above
verification theorem: it checks the actual output, regardless of source
acceptance. A particular intended candidate routine must separately
specify its behavior on source NO or timeout. This is critical if
substituting an arbitrary descriptor.

## E1276.2 — Actual original full record, first-terminal, crop

The new compositional theorem, written in
`PositiveNativeRecord.lean`, is an exact WRep interface on the single
outer input

$$
  w=\operatorname{encode}[
       \operatorname{markedCode}(H),x,F,U(B)],
 \qquad U(B)=1^B .
$$

A single fixed native represented function of (w) (not a separate
program chosen after knowing the answer) produces the marked decision
table (A(H,x)), its original full bounded record through (B), its
unary first-terminal time, and the exact cropped record. The full record
is
$$
  \operatorname{data}(A.q,F,B,
         \operatorname{traceWord}(A,F,B),0),
$$
where the trace contains the *original* chronological native
configurations of (A), not the execution trace of the program emitting
that record.

Proof: form `compilerArg = packFields [nth 0,nth 1]`; compose the
existing `pos` kernel. Then form
`recordArg = packFields [compiler,nth 2,nth 3]`. Its value is exactly
`DynamicTraceAssembly.input A F B`. Invoke the pinned
`DynamicConfigIndexFull.actualRowAt_native`, which is one fixed native
WRep for the variable decision code and all indices through explicit
unary (B), and the pinned `DynamicTraceAssembly.full_rep/full_exact`
to obtain the exact full word. Compose the existing
`CanonicalTimeNative.timeWord_rep/timeWord_exact` and
`CanonicalTraceCrop.crop_rep/crop_exact`, then pack the four fields.
The WRep composition theorem physically runs generated input via
the pinned `PaperIIPCMWordCompFull.wordComp` (E1268 audit). It is
not a hypothetical oracle or a claim about only polynomial output
length. The mathematical first terminal is bounded and defaults to 0
on timeout, so hitting the deadline rather than merely reaching a
terminal at some unbounded time matters.

No need to reimplement a general variable search interpreter as a
standalone kernel for this positive verification application. We already
have an actual variable serializer *into decision code*, and the
existing variable decision evaluator applied to that actual compiled
code supplies every physical record. For a supplied raw source result
we can also invoke the old `PCMRunSearchFull.runSearch` for fixed
Routine; that is not itself a uniform variable-code arbitrary-clock
solver.

## E1276.3 — Fresh checked first-terminal bridge on the original native transition

If an actual (A)-run from native initial configuration at horizon (B)
has live predecessor configurations at all (i<t), actual endpoint
(z) at (t\le B), and (z.state\ge A.q), then the genuine
`firstTerminal` equals `some t`. Neither an invented semantic
trace nor a machine accepting answer bit is an assumption in this
claim. This follows from the pinned first-terminal characterization
and exact equality between the native iterate and actual
`makeChain` index. In particular if the generated source's terminal
time is (t<B) and the above elapsed upper bound is at most (B),
the first-terminal time of the compiled positive verifier is exactly
the report ticks, its verdict agrees with the raw verifier, and its
canonical trace check succeeds.

`FirstTerminalNative.lean` is a lightweight independent replay
against actual `PaperIILoader`/native `PaperI` imports. Only the
original recurrence/characterization lemmas are recopied from pinned
`PaperIIFairProducer` and `PaperIISourceModel` to avoid the large
transitive import tree. It proves new
`first_from_actual_prefix`, without postulates, using the original
native step. It also checks eight concrete legal-shaped decision-table
executions including zero horizon, YES, NO, one-, two-, and three-step
terminal behavior and timeout. Fresh Lean 4.26.0 passed all eight;
`first_from_actual_prefix` depends only on propext, Classical.choice,
Quot.sound, not sorryAx. See `first_terminal_replay.log`.

The actual source composition in PositiveNativeRecord.lean is a
source-level construction/proof draft; a fresh elaboration of the
full imported stack was not possible on this recovered workspace.
`full_replay.log` records the immediate missing compiled import.
Do not count its declarations as freshly Lean checked. The cited
component statements in the pinned source have their own checked
project audit artifacts, but this does not certify the new conjunction
or substitute for a full modern replay. In particular the existing
pinned code statements were inspected directly, not invented or
inferred from names.

## E1276.4 — Scope and next obstacle

The output interface here has explicit **unary** horizon, and produces
records of the actual positive specialized controller given an actual
legal search source and variable literal virtual input. The exact
positive proof supplies its termination bound when that source has
a proved bound. An independently named, source-family-wide
polynomial bound for selected input and source is still required
before setting (B) to a fixed polynomial in a problem scale (d).
The bound does not become polynomial in a *binary* clock merely by
replacing unary notation.

The canonical clock record itself is already represented by pinned
`CanonicalClockNative.clock_from_formed_recursion` with
`SourceCNComplete.recursion_native`, and
`CanonicalClockHull.clockInput_exact` on the full record and
explicit unary degree. Thus the original clock is not an unimplemented
kernel either. Its validity still requires actual
(1\le\tau\le(|F|+2)^D), checked by
`CanonicalRecords.clockWord_valid`. This cycle does not infer those
conditions from arbitrary search code.

Remaining E-track work in the current cutoff application is to
identify an actual represented bounded candidate-source family,
including exact descriptor enumeration/specialization, suppression
of malformed, timeout and NO output when intended, all uniform
resource constraints, and the negative branch or candidate
selection protocol. Verify that its real generated code is the
controller used by the L/KPT failure matrix and that the actual
record interface is the one the extracted terms consume. Existing
`ControllerSourceAtFinish.sourceCode_rep/sourceCode_exact` requires
a separately supplied exact preSpec wrapper serializer; the previous
source-family theorem must be checked at its actual premises.
None of these is solved by merely calling the positive compiler.
No new PV1/P vs NP nonproof is claimed.

## Reproduction

Run the pinned Lean 4.26.0 with existing `PaperI.olean` and
`PaperIILoader.olean` supplied on LEAN_PATH, and invoke
`lean FirstTerminalNative.lean`. The separate
`PositiveNativeRecord.lean` should be compiled only after the
three actual imported pinned modules and their full dependencies
have been built in the project's established toolchain. No remote
changes were made.
