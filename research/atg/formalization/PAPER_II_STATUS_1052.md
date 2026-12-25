# Paper II native Boolean composition — Cycle 1052

## Native first-bit observer

The new actual decision table simulates a genuinely terminal legal two-work search source. Its finite-control state is (3s+p), where (s) is the *actual* current source state and (p=0,1,2) respectively means no previous emit, first bit false, first bit true. All native work/input actions are unchanged; no output is re-read from an inaccessible append-only tape. Every real source live transition updates (p) only on the first nonzero append. At the actual accepted terminal the physical decision table executes one additional stationary transition to accept iff (p=2); rejected sources return false. It never converts a source timeout into acceptance.

The native source-prefix proof shows exact equality of both work tapes and all three physical heads, and proves the state's tag is the first bit of the actual accumulated output. The actual earliest source terminal is found semantically and the table is simulated only through that real terminal. A total normalized source whose output is ([b,true]) is therefore converted into a BRep Boolean function, with clock ((|F|+2)^{d+1}) dominating (t+1) when the normalized source's fixed clock is ((|F|+2)^d).

The standalone theorem `PCMFirstBit.boolComp_of_native_closures` combines the exact prior interfaces of marked normalization, Boolean-to-word, and unrestricted word composition:
- C1049 `PCMNormalizeSearch.normalize_WRep`;
- C1047 `PCMBoolWordFull.boolWord`;
- C1051 `PCMWordCompFull.wordComp`.
All three have exactly matching types (normalizer's baseRun is definitionally the same literal native iteration). It follows that `boolComp` needs no further mathematical hypothesis. Exact combined dependency replay is tracked separately; see verified inventory.

## Remaining direct native work

Once the verified prior closure signatures are re-imported and linked, twelve of sixteen kernels are discharged. The four genuinely remaining named kernels are `verify`, `table`, `permit`, and `produce`. Cycle 1052's independent table branch is tracked separately. No claim that PCM itself or endpoint arithmetic model closure or conditional independence is complete.

For actual `verifyPair`: Paper I's authentic fixed-assignment scanner has relevant literal token transitions, precisely matching the three-bit CNF token encoding. A standalone verifier still needs the real unary pair split, assignment marker validation, physical tape load, bounded virtual formula end (not the pair's true right edge), and width *equality* (not merely in-bounds). If the assignment is nonempty, an exact width witness is seeing at least one valid literal at its final actual cell. If assignment is empty, no name is permissible; the empty CNF is accepted. The scanner's SAT search carry branch must be replaced by immediate genuine reject; malformed token paths remain reject.

For actual permit: the literal log enumerates candidate words wordAt(s) of at most log₂(s+1) bits. This means a single-exponential in candidate bit-length native verification bound suffices for a polynomial in unary permit stage. Nevertheless the actual nested event-certificate parser, variable-descriptor exact bounded trace validation and numeric comparison have not been natively compiled. No arbitrary FP closure has been assumed.

## Exact checked inventory

`PaperIIPCMFirstBit.lean` passed pinned Lean 4.26.0 on the exact freshly rebuilt prior 36-row SearchTwin source. All four printed theorem axiom sets are standard (propext, Classical.choice, Quot.sound), without sorryAx. The file is frozen under SHA256 f0d29bbda7586ff9030eb355271cd1ced5800cfaf6f0cbe69d5eca204513602d. The cached prior C1051 full import graph was lost on cloud reset; the two direct glue files `PaperIIPCMBooleanComp.lean.draft` and `PaperIIPCMRemaining1052.lean.draft` are explicitly unverified handoff drafts and excluded from the Lean module inventory. Consequently the official named-kernel count remains 11/16 until the real direct glue compiles, despite the demonstrated native observer and generic exact interface reduction.

Second checked module: PaperIIPCMFirstBitNormalized.lean, exact prior normalizer and boolWord imported; singleton and boolComp_of_wordComp Lean PASS with standard axioms only. Fixed hash in manifest. Only direct C1051 wordComp import glue remains unverified.
