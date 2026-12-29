# Z2459 — repair the literal tape contract and physical terminal cleanup

## Checked result

The previous Z2451 exact BodyContract and MalformedContract are not realizable as stated: a PNP.TM zipper retains allocated cells even when overwritten by blanks. PhysicalTapeRepair.steps_cells proves allocated length monotone for every actual machine execution. PhysicalLinkedRepair.impossible_old_body and impossible_old_malformed instantiate the contradiction with concrete legal and illegal raw inputs. This invalidates the old implementation premise, not the formal Lean implications that assume it.

The repair uses Tape.TapeEquiv (same infinite tape contents) rather than raw zipper equality and only requires actual reachable square-prefix suffixes. The loop and verdict machine are unchanged. The actual ordinary repeat-link semantics lift through the repaired contract, and per-fixed-prefix paid polynomial cost is still valid. FixedExecRepair.local_exec_equiv and bad_exec_equiv instantiate ROOT2463's exact LocalExec/BadExec from the repaired contracts.

PhysicalTerminal.eraseToAnswer is a concrete one-state ordinary physical eraser that traverses the contiguous nonblank input/workspace, writes the verdict and rejects to stop the outer loop. It uses the checked infinite-tape equivalence and takes exactly one step per traversed cell plus final answer. No arbitrary output history is assumed.

14 audited declarations are clean in four files, using Lean 4.26.0 and no sorryAx. D2458 separately checked actual represented WRep code/rank/trace/clock names; ROOT2463 checked native bounded physical terminal reconstruction and assembly.

## Still open

Actual construction of the one ordinary dynamic body satisfying BodyEquiv/MalformedEquiv, including real tuple parsing, dynamically generated historical native descriptors of varying size/degree, exact unary full clock allocation, historical search and decision interpretation, legal pack normalization and receipts, stage-local rewrite and continuation. The old archival fixed-descriptor source wrappers do not supply a uniform arbitrary-degree runtime.

A promising exact paid-clock mechanism is a unary trial t and the already checked capped-power recurrence (CanonicalClockFormed.clockCode, SourceCNComplete.recursion_native): for b≥1, its length at cap t+1 equals t exactly when t=b^d, so one can scan the unary trials and stop at the first exact clock, paying O(B) iterations polynomial in each explicit trial length instead of requiring uncapped variable exponentiation in FP. PaidClockTest and PhysicalSchedule are unverified drafts (excluded from the manifest); neither is claimed as formalized.

No full BRCP positive model, I3/U2, or new P-vs-NP independence theorem is claimed. No network publication.
