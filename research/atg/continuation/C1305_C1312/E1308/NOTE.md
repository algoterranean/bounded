# E1308 — Native physical status strip and dispatch at normalized candidate interface

E1300 physically tagged every completed original search output with
its original YES/NO bit. E1308 now supplies the complementary constant
native decision-code gate that removes and interprets exactly that
status bit from the original normalized contiguous candidate tape
before a raw SAT verifier can receive the word.

## E1308.1 — Exact existing normalized layout

The verified `normalized_literal` identifies this gate's layout
with the pinned normalized source endpoint: external input head
zero, all five work heads zero, work tape one holds the actual
contiguous raw candidate trits followed by blank cells, and work
tapes zero, two, three and four are blank. This is precisely the
inner `KeyMove.initialCfg a [] T` layout used by
`NormalizedCleanup.final_layout` and `DynamicPositive.actual_runs`;
in this theorem the tag is part of the payload input, not a separately
trusted bit. The theorem uses the original literal tape representation
of the actual native machine, not an alternate abstract tape model.

The new gate is a constant five-state legal decision controller
(4860 actual rows) and the original parser accepts its exact marked
serialized table. The verified `gate_rule` extracts its actual
rule from scanned trits and actual table index.

## E1308.2 — Physical scan, strip and dispatch

The controller performs the following actual native steps:

1. Set one scratch origin marker on work tape two.
2. Scan right along contiguous candidate tape one, moving tape two
   head in lockstep until the first physical blank.
3. Retreat exactly one actual tape cell to the last candidate trit.
4. Test the tag and erase that one cell. Status true selects branch
   three; status false selects branch four.
5. Rewind both moving work heads until tape two sees the origin
   marker; erase that marker and terminate in state five (YES)
   or six (NO) according to the tested actual bit.

The checked theorem `strip_tag` proves that the one physical write
converts the concrete tape of a++[b] to the concrete tape of a,
not to a fresh supplied assignment. The checked `finish` and
`rewind` prove origin recovery and scratch erasure. All other work
tapes stay blank, and the external raw SAT input/read head stays
unchanged. The gate never examines SAT truth, solving nothing beyond
the intended source status and raw candidate transport.

On an actual missing-tag empty tape the gate clears scratch and
rejects after two ticks (`empty_reject`). A nonempty **partial**
source output may end in either bit and must not be passed here as
a completed tagged source. E1300's completed-source and E1284's
native terminal guards remain necessary. A raw empty *valid*
candidate with a true tag is distinct from an entirely untagged
empty tape.

## E1308.3 — Exact whole trajectory and first-terminal time

For arbitrary raw candidate a, actual flag b, arbitrary external
formula F, and physical tape horizon T with |a|+1 <= T, the checked
`exact_run` proves exactly

```text
iterate step (cfg T 0 0 (sym (a++[b])) blank) (2*|a|+5)
  = cfg T (if b then 5 else 6) 0 (sym a) blank.
```

The cost is setup one, right scan |a|+1, retreat one, strip one,
rewind |a|, finish one. The checked `exact_live` proves every
earlier state is live, including the false-flag branch.
`exact_first` gives the original mathematical first terminal
option some (2*|a|+5), within any explicit simulation bound at least
that large. The condition on T is a physical-space condition for
this stand-alone gate; a containing native certificate must separately
charge the actual preceding source time, gate ticks, remaining
verifier ticks, and its declared inclusive external clock.

The endpoint is exactly the existing origin layout for the *raw*
candidate a. Thus the actual verifier's input no longer contains
the status bit. This proves a substantive physical interface
previously only identified semantically in E1292/E1300.

## E1308.4 — Integration boundary

The pinned `NormalizedCleanup.normalized_ready` already emits the
literal unmodified source word on tape one, with all heads at origin
and scratch blank. For the E1300 flagged source that word is a++[b]
at its true source completion, and E1308 strips the actual tag.
For status true, the pinned `DynamicVerifier.runtime_verifies` has
the right source configuration to operate on the original raw a.
For status false, an outer controller may route the gate's genuine
NO without calling the positive verifier. The existing actual
`Comparator.branchCode` / `FiniteList.run_branch_then` and
`ControllerStageNative.link` are appropriate relocation and
serialized-code composition primitives. A composed candidate
machine must preserve the precise branch entry labels and charge
the gate's actual extra time. It must not simply feed a++[b] as
the SAT assignment, nor apply an unconditional last-bit strip
that discards a false status tag.

The present theorem is the complete physical status-aware dispatch
gate itself, with exact existing normalized layout. No fresh
elaboration of the heavy incorporated DynamicPositive/WRep
composite was performed. Also, the E1300 variable source flag
serializer is separate: original rows must be re-encoded using
the increased destination width from q to q+2. The pinned
`PCMCodeTable.rows .search` and
`ControllerRelocateRow.relocateRow` are concrete supported kernels;
the latter can use identity mapped destinations by setting live
offset 0 and YES/NO destinations q, q+1, then new width q+2.
Although rowBits currently ignores Kind and thus permits a
search-row identity re-emitter, the actual complete source table
serializer still needs its own native represented composition and
exact proof. Do not count that as freshly checked by this gate.

Neither a source candidate family's uniform bound nor the actual
negative branch of any KPT refuter follows from this transport.
No new conventional P=NP independence theorem is claimed.

## E1308.5 — Fresh replay and tests

After a workspace restoration Lean 4.26.0 was reinstalled and the
actual dependencies PaperI, PaperIILoader, E1276 FirstTerminalNative,
E1284 CanonicalDeadline, E1292 CappedSourceResult, and E1300
PhysicalSourceFlag were replayed locally (logs supplied). The new
StatusStrip.lean imports only FirstTerminalNative and inherits
the real PaperI/Loader native model, not the heavy Mathlib graph.
All of its theorem declarations elaborated, ten principal axiom
probes report no sorryAx, and ten native execution controls passed.
Eight compare the *entire* original actual configuration after
the gate, including tape cells, heads and terminal state; two
check missing-tag rejection and exact nontrivial first-terminal
time. Both true and false tags, raw empty and nonempty candidates,
and minimum physical-space layouts are included. All source and
results are local only; no remote changes.
