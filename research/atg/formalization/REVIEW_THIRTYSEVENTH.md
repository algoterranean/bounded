# Independent Cycle 1062 scope review

The frozen exact-source audit records each newly replayed Lean file and its
transitive printed axiom dependencies; the previous source inventory is
preserved byte-for-byte. This is an incremental independent kernel replay,
not a claim that every old source was freshly rebuilt again. Named theorem
counts and printed definition/instance checks are different metrics.

## Paper II: actual numerical LCC to the native source-coordinate problem

The original concrete PCM construction has all sixteen separately fixed
native programming kernels checked. This cycle closes a different
interface: the effective enumeration and the marking mismatch between
that construction and the source-model construction.

* `PCMSourceNormalization.sourceOf_value` and `sourceAt_unary` in
  `PaperIIPCMSourceNormalization.lean`: every enumerated clocked search
  routine (including invalid code) gives a genuine total native source
  routine; under the original unary input its raw value is exactly
  `(H j m).dropLast`. Actual clock timeout behavior and literal rejected
  output are preserved; no noncomputable enumeration of proof-bearing
  total routines is used.
* `PCMSourceCoverage.sourceCovers` and `clockedIndex_H` in
  `PaperIIPCMSourceCoverage.lean`: every genuine total native source
  routine is reached by the effective enumeration at an explicit
  code index. The source coefficient is absorbed in a larger ordinary
  polynomial clock, and the corresponding enumerated search output is
  its literally marked value, for all standard inputs.
* `PCMLCCSourceBridge.source_pcm_lcc` in
  `PaperIIPCMLCCSourceBridge.lean`: from the original external PCM
  hypothesis obtains a genuinely unbounded unary physical-word large
  set and LCC for the same effective covered source family on both
  sides, with rawV and sourceNeg. Compatibility uses canonical
  re-marked representatives. Coverage strips a marker only after
  actual positive acceptance or successful negative-payload decoding.
  This matters: arbitrary malformed H outputs are not necessarily
  marked.
* `PCMSourceProblem.exists_actual_problem` in
  `PaperIIPCMSourceProblem.lean`: instantiates the existing actual
  source-coordinate Problem with that specific family, literal
  negative relation and nested square-prefix schedule. Compatibility,
  coverage, unboundedness and fairness are proved rather than assumed.
  The residual `NegativeImplementation` is explicit: exact negative
  local native code/report semantics, stable report shape, readiness,
  and polynomial time. It is **not** yet discharged. In particular,
  the previous native implementation of `permitKernel r` for every
  externally fixed r is not a uniform native implementation of the
  original variable-ordinal R payload checker. Representation of
  the remaining canonical code/time/trace/clock constructors is a
  separate closure obligation. No new theorem claims unconditional PCM,
  P≠NP, or a full conventional bounded-arithmetic separation.

## Other new proof tracks

The independent exact replay inventory below is authoritative regarding
which final sources count. Owner-PASS drafts without exact independent
replay are not included in this count. See individual owner status
notes for exact theorem scopes; in particular physical local/source
simulator facts must not be read as unconditional logical endpoint
independence, and an explicit formation/closure interface must not be
read as a completed standard theory translation.

### Additional Paper II integration
The actual native `WRep` and genuine polynomial-time `SourceModel.Routine`
interfaces are now linked in both directions; the fixed-standard-arity
environment encoding, typed environment closure, uniform syntax and matrix
compilation are explicit. Uniform actual bounded recursion remains a
separate primitive (physical individual steps and virtual chronology are
not an end-to-end recursion compiler). The canonical time extractor and
trace crop now derive the exact represented shorter record from a
represented full bounded native trace, narrowing the remaining record
construction obligations. `PaperIIPCMConditionalLiteral1062.lean` is a
literal combined conditional theorem, not a proof of the independent
premises: PCM, NegativeImplementation, UniformRecursion, SimulatedRecords,
and the standard native SAT lower premise are all retained.

### Paper I standard computational interface
The actual single physical tape PNP simulation from the original budgeted
input is verified, including initializer and exact prepared transition
trajectory. `single_tape_simulation_exact` and its conventional
corollaries remove the previous single-tape simulation assumption.
The remaining source-word transducer and standard NP-completeness
premises are stated explicitly; this is not a proof of P ≠ NP.
The separate finite source name guard is only a component of that
transducer.

### Paper I MFV
The new literal reverse array/path components strengthen the bounded
evaluation checker. A complete source/program/model transfer must still
be distinguished from a checked local residue or slot formula. No
additional MFV logical endpoint claim follows from a partial reverse
compiler.
