# E1317 — Actual native status-aware SAT-verifier composition

This cycle closes the **physical** status-aware positive verifier and
original-source composition, not the variable WRep descriptor
serializer. All the principal new theorems are freshly checked in Lean
4.26.0. A crucial new build fact is that `PaperIIDynamicVerifier`
and `PaperIIDynamicPositive` have a relatively small Std/Std.Tactic
dependency closure, distinct from the much larger WRep/model-layer
compiler. Their actual source modules and all required pinned imports
were successfully rebuilt locally.

## E1317.1 — Actual native conditional branch, not speculative evaluation

`GatedContinuation.lean` constructs

```text
gated D = Comparator.branchCode StatusStrip.gate D 0 (D.q+1)
```

for arbitrary legal actual native decision continuation D. It is
legal, parses from its exact marked native serialization and has
5+D.q live states. The checked `cfg_key` proves that the E1308
candidate layout is literally the original `KeyMove.initialCfg`
layout. The checked `gate_runs` connects the original E1308 actual
iterate with the pinned finite-run/live-predecessor predicate.

- True-tag theorem `accept_runs`: the gate physically strips the
  actual tag, enters the genuine D state zero on the original
  untagged raw candidate at the true work origins, and executes
  D's actual run of u steps at the correct five-state relocation.
  The complete first-terminal time is 2|a|+5+u if D's endpoint is
  terminal. Its original YES/NO state is retained.
- False-tag theorems `reject_runs`, `reject_first`: the combined
  machine exits directly to its genuine NO label at exactly
  2|a|+5 steps, with raw candidate restored and scratch clear,
  **without assuming anything about D's termination or answer**.
  The stronger `reject_no_D` proves every actual predecessor state
  belongs to the gate's original state block (strictly below five).
  Hence no appended verifier state is speculatively executed.

As an independent concrete verifier, compose the actual original
`KeyMove.moveCode` with actual original `Comparator.code`:
it moves the true raw candidate from one work tape to zero, then
compares the actual external input string. `eqVerifier_runs` and
`gated_eq_first` prove its genuine exact computation and combined
terminal verdict, with acceptance exactly true status flag AND
candidate equals external input. This is an actual equality
verifier, not a substitute SAT solver. Eight concrete executions
with equal/unequal strings, empty/nonempty words and true/false tags
passed, including their exact terminal times.

## E1317.2 — Actual pinned raw SAT verifier, with source status

`StatusSAT.lean` instantiates the exact native continuation D
with the existing genuine `DynamicVerifier.code` (not the equality
example or an abstract verifier). The previous verified
`DynamicVerifier.runtime_verifies` and `terminal_layout` are
used directly.

For the actual endpoint raw candidate a and physical tag b,
`runtime_status` proves the genuine first-terminal-prefix run,
from `KeyMove.initialCfg (a++[b]) [] T`, with elapsed time

```text
2|a|+5 + (if b then DynamicVerifier.verifyTime a F else 0).
```

The real terminal state is YES exactly when

```text
b AND DynamicLCC.rawV F a
```

which is the original raw SAT verification predicate applied to a,
not to the tagged assignment. The final physical configuration
contains the raw a in the prescribed layout with all heads at the
true origin. The false branch returns actual NO even if a is
a satisfying assignment, and the original SAT verifier is skipped.

This changes the *source acceptance provenance contract*, not
the original witness-validity theorem or mathematical SAT
semantics. In particular an old raw output that verifies remains a
valid satisfying assignment even if its source rejected; this
new controller explicitly requires original source acceptance
when that stronger contract is desired.

## E1317.3 — Original actual source to original actual SAT decision

`StatusSAT.positiveCode` composes the existing actual native
`NormalizedSearch.code H x` with the new status-aware SAT code.
`positive_runs` and `positive_ready` are checked for an actual
search source trajectory that reaches terminal with actual tagged
output a++[b].

More importantly, new `originalCode H x` uses E1300's
`PhysicalSourceFlag1300.flagged H` as the original normalized source,
so H itself need not generate any explicit tag. The original
actual H terminal labels generate the genuine status bit as a real
native transition. The new theorem `original_ready` integrates
all four physical components:

1. E1300 flag append: native original H completes at t and actually
   writes one status bit at t+1.
2. Existing normalized actual search: executes that flagged source
   on literal x and clears source scratch, producing the true
   tagged payload on the actual work tape.
3. E1308 status strip: sole status trit is tested and erased,
   returning the raw candidate in the existing verifier layout.
4. Actual pinned DynamicVerifier: is invoked precisely if the
   original source accepted, and evaluates the original raw CNF
   formula F on the genuinely produced raw assignment.

The theorem uses any legal native search code H, literal x and
physical horizon T, with actual original first terminal at t and
t+1<T. If c is the original H source endpoint, then the combined
actual decision-machine report is checkReady and

```text
checkOK (originalCode H x) report
 iff c.state=H.q AND DynamicLCC.rawV F c.output=true.
```

The actual ticks are 4(t+1)+7 for the normalized flagged source,
plus 2|c.output|+5 for strip/dispatch, plus the original native
SAT verifier time only on original source YES. The whole controller
is legal and constructed without evaluating the original source
or inserting its answer or F into the table. This is an end-to-end
actual original-source status-gated positive verifier theorem.

The supplied horizon is physical space and supports the original
source. A conventional bounded terminal certificate for a selected
external clock still additionally requires total report ticks at
most the chosen simulation horizon and the declared positive
polynomial clock. Use E1284 canonical exact deadline/clock adapter
to preserve those conditions. This does not provide a uniform
resource bound for an arbitrary family of H machines, nor a
solution to the negative branch or extracted-refuter nonproof.

## E1317.4 — Remaining represented variable table compilation

The new code construction is a real Lean Map/row construction
with legal physical native rows and proved whole execution. It is
not yet a WRep function of arbitrary variable original marked
H and x. The older native variable serializer
`ControllerStageCompile1067.pos_rep/pos_exact` targets its exact
old `DynamicPositive.code`, rather than the new status-aware code;
do not silently identify them.

For a genuine variable WRep serializer, the still-needed variable
`flagged H` table emitter must preserve original rows and widen
all serialized destinations from q to q+2, adding exactly the 72
physical flag rows. Then compose the existing
`ControllerNormalizeTable1067.serialize` and the pinned actual
variable `ControllerStageNative.link` with the constant fully
checked native `StatusSAT.code` table. This is now a precise
remaining serialization target, rather than an unconstructed
positive verifier trajectory. The much heavier WRep/model
dependencies have not been rebuilt in this cycle.

No unrestricted SAT algorithm, defeating arbitrary refuter,
or new PV1 independence assertion follows from this composition.

## E1317.5 — Fresh verification and provenance

- GatedContinuation.lean was freshly checked against the original
  pinned PaperIIComparator, PaperIIKeyMove and PaperIIFiniteList
  imports, and E1308 StatusStrip. Its principal theorem axiom
  probes have no sorryAx; eight concrete actual comparator tests pass.
- The original pinned DynamicVerifier and DynamicPositive (full
  relevant Std-only closure) were rebuilt successfully, including
  PaperII, GeneratedList, DynamicStages, DynamicLCC,
  LiteralVerifier, FixedInput, LiteralGenerator, LiteralCandidate,
  FairProducer, NormalizedSearch, NormalizedCleanup and NormalizedFair.
  Individual fresh replay logs are supplied, with no claim about
  unrelated Mathlib-heavy WRep dependencies.
- StatusSAT.lean was freshly elaborated and compiled as an olean;
  all seven principal axiom probes in StatusSAT.theorem.log report
  only propext, Classical.choice, Quot.sound.
- Five actual native SAT executions were evaluated in the initial
  combined theorem-and-controls invocation, then the unchanged
  controls were split into StatusSATControls.lean to make proof
  replay independent of large finite execution costs. The completed
  combined invocation StatusSAT.log reports true, false, true,
  false, false: empty CNF with accepted empty assignment, same
  assignment with rejected status, positive unit clause with true
  candidate and accepted status, same clause with invalid false
  candidate, and the satisfying candidate with rejected status.
  Every control passed native_decide. The theorem-only fresh
  invocation used the final separated file. No remote changes.
