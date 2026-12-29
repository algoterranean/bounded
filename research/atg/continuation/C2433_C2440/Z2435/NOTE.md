# Z2435: runtime seed specialization, physical native histories and one common degree

Unlike Z2427's finite literal table, this cycle does not run any pack generator or checker during code synthesis. It specializes **any legal actual native decision program** receiving the full virtual input seed ++ [false] ++ query, preserving the arbitrary physical query and all five original work tapes. Prefix positions are stored in finite control; the physical left sentinel represents the delimiter. Leaving the prefix enters the physical query at its sentinel; moving left from that sentinel returns to the prefix. There are no extra simulation ticks or source computation snapshots.

- PrefixRuntime.lean: exact virtual input reading and exact head motion over both boundaries, including empty seed/query and end-of-input clamp.
- PrefixCode.lean: actual native legal code table, physical row/step correspondence, work tape preservation.
- PrefixHistory.lean: exact initial configuration and entire literal chronological history simulation, first terminal preservation, polynomial marked-code size in source table size and seed length. For fixed source code with q live states, specialized code has q(|seed|+2) states.
- PrefixClock.lean: actual native Term and packed checker/clock transfer. For each fixed exterior source degree d, one seed-dependent internal degree (|seed|+2)d bounds the unchanged physical history on every query. More importantly, the common degree (|seed|+2)^2 works eventually for **every fixed** d, and is independent of both query and selected fixed stage.

## Not completed

We did not produce the entire BRCP dynamic source program. It requires actual native implementation of fair descriptor enumeration, clocked source program evaluation, roster framing, positive witness checks, residual negative checker, literal query scan, and stopping at the first applicable pack. The prefix compiler here accepts any legal actual source table; the table must still be furnished and its eventual per-roster runtime/answer properties proved. The new compiler's output is polynomial and defined by explicit rows independent of query, but its actual WRep serializer is not yet kernel-checked. The attempted PrefixEmit.lean.draft uses old native ControllerRepOn numerals/table kernels, blocked because PaperIIControllerRepOn.olean and its dependencies have not been replayed. It is not a checked module and is excluded from audit. No arbitrary solver or model existence premise used to prove physical specialization. Full I3/U2 remain open at this layer.

No archive edits, no commits/pushes.

## ROOT2439 bridge follow-up

PrefixLiteral.lean adds ten independently replayed theorem checks. It uses the archived exact firstRecord_complete proof (PaperITerminalFormula.lean:179), but exposes **specific deterministic names**, rather than obtaining arbitrary existential witnesses: rankName = marked contiguous rankWord(rankRows q); traceName = actual packTrace(rankRows q, encoded chronological configurations); clockName = actual one-hot capped recurrence packClock. The static code/rank formula, firstRecord formula and packed clock check are all established for these precise encodings. The final specialized_nat_packet theorem additionally converts each packed word back to Nat via the actual BinaryPVCut.decodeBits and proves that Nat.bits is literally the same word. This is exactly the pointwise format required by ROOT2439 NativeSolverData (including q, width q, raw length, first-terminal time, common degree, and signed concrete verdict). It does **not** establish that the entire code/rank/trace/clock sequences are represented or that their supplied source BRCP executions exist. Those remain native uniform compilation/physical production obligations.

All five checked modules now have 27 #print axioms declarations, no sorryAx and no new axioms. PrefixEmit.lean.draft remains unbuilt and excluded from that count.
