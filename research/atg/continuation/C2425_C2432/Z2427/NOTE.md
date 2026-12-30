# C2427: literal roster native compilation and paid histories (BRCP I3/U2)

This cycle closes an actual finite native compilation layer, not the full BRCP simultaneous model. It imports the historical PaperI/PaperIILoader native machine and the checked Z2419 concrete advice/pack files. No historical edits and no Git push.

## Exact construction

For a finite literal list L of raw physical words, enumerate all prefixes (including the empty root) and compile each prefix into one live state. The machine's actual five work tapes stay blank. It scans input once, updating to the state for the newly read prefix or rejecting immediately if that prefix is absent, and accepts at the physical end-of-input sentinel exactly when the full word is in L. The code's state table depends on L only, never on the queried word. Duplicate prefixes are harmless.

- NativeRoster.lean: exact state index, legal actual native transition rows, real physical start and matching transitions, exact initialization and step.
- NativeRosterRun.lean: exact first-failure and end transitions, prefix chronology, genuine first-terminal native histories on both polarities, and runtime ≤ n+2 where n is physical input length. Code has B=2+sum_{F∈L}(|F|+1) live states and its actual marked code size is ≤ B+2+972 B(B+24). This is an exterior polynomial bound.
- NativeRosterPack.lean: actual BRCP pack positive-label extraction, exact native Term with degree 1, legality/serialization, and actual positive row soundness. Historical raw roster words are marked but the physical tape word is unmarked; the markedPackCode adapter strips exactly one valid marker and proves literal membership preservation. Full packed trace and packed clock encoders use actual historical checks.

## Remaining gap

This construction is a genuine native compiler from a **supplied finite literal roster/pack**, not yet the single fixed universal roster-aware controller for every standard program pair on a varying seed m. For any fixed finite list of ordinary FP pack programs, their precomputed outputs can be compiled (external standard polynomial cost, depending on that finite list). But a uniformly FP represented code e_m cannot in general evaluate longer and longer prefixes of arbitrary polynomial-degree producers offline. This invalidates using this static compiler as a shortcut to I3/U2. A single fixed runtime parser/checker and all-stage interpreter is still needed, with physical source compiler, exact time/record bounds and represented closure. ROOT2431 now provides the exact closed numeric advice quotient and finite roster cardinality representation; this does not by itself supply the physical interpreter. The construction here gives a concrete uniformly query-independent finite-stage kernel and benchmark for the missing dynamic implementation.

The genuine history and clock result is at the level of the native physical Term, checkPackedTrace and checkPackedClock. Full Q name realization and model transfer are not asserted. No complete I3/U2 theorem claimed.

## Replay

Lean 4.26.0; LEAN_PATH contains the previously checked Z2419 olean directory, the historical archive replay directory (including PaperIILoader), and Mathlib/package olean directories. Build in order NativeRoster.lean, NativeRosterRun.lean, NativeRosterPack.lean. Logs print axioms for 26 checked theorem declarations; no sorryAx or new axioms. All files are local source and logs (not a tar archive).
