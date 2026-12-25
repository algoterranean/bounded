# Paper II native compiler — Cycle 1051

## Main result: unrestricted wordComp COMPLETE

The full actual unrestricted wordComp primitive is now checked in Lean:
∀ f g, WRep f → WRep g → WRep (fun X => f (g X)).

Both normalized sources have genuine accepted terminal bounds and exact logical output, not double markers. The outer native search table runs generator g with its exact internally generated clock, writes its true logical output as generated read-only input and an origin track, resets the two actual work sectors, simulates f against those actual input data/sentinel tracks with actual clamped input motion, and emits only the exact genuine f output plus a single marker. The second generator uses a known terminal normalized source and true supplied packed capacity. If source exponents are a,c, the common virtual capacity is b^d for d=a+(a+2)c+3 (b=|X|+2), dominating both ordinary source runs and generated input length; outer physical exponent 2d+16 pays actual generator, reset, second simulation, four skip phases and marked drain. No arbitrary semantic substitution or hidden input read.

- PaperIIPCMCompositionPhases.lean: actual one- and two-work decision phases embedded into two-work native search with no append. Untouched timer and output retained.
- PaperIIPCMNativePhaseList.lean: actual fixed finite list of native search phase tables linked by literal state offsets and physical tape orientation. True first terminals transfer to next phase without inventing extra chronological steps.
- PaperIIPCMPackedDrainList.lean: arbitrary consecutive physical sector skips without append; actual four skips to fifth output sector, three genuine moves, exact output drain and true final marker.
- PaperIIPCMCompositionPipeline.lean: actual generator/packed-reset/second-source physical execution with exact intermediate sector contents, generated input and preserved timer. Depends on independently produced bridge755 SourceGeneratedFullPacked, SourcePackedResetReady and SourceVirtualPhysicalRun proofs.
- PaperIIPCMCompositionRelink.lean: actual single native search table chronological composition of all foregoing phases returns exactly mark(Y) for source P(X)=F, second source Q(F)=Y under explicit true terminal/clock conditions.
- PaperIIPCMWordCompFull.lean: discharges those conditions from ordinary TotalRaw normalization, derives the fixed polynomial bound and unrestricted WRep composition. Both totalComp and wordComp checked with standard axioms only.
- PaperIIPCMRemaining1051.lean: eleven of sixteen native kernel fields now implemented. Five remain: boolComp, verify, table, permit, produce. PCM hypothesis and endpoint arithmetic/model proof still separate.

## Additional checked foundational variants

- PaperIIPCMGeneratedTracks.lean and PaperIIPCMGeneratedFinalize.lean: alternate generator full source phase from actual marked source output with explicit boundary1/2 tracks. Real final source marker replacement, genuine synchronized heads rewind to physical left boundary while preserving both old source work tapes. Full actual generate theorem. The main wordComp uses the separately checked origin-only bridge generator with normalized logical f output, avoiding the marker replacement.
- PaperIIPCMFromPacked.lean: general actual packed source prefix simulator from arbitrary supplied good five-work nonblank initial data with true initialized heads zero, bounded source capacity and arbitrary valid external input head.
- PaperIIPCMVirtualPerm.lean: actual generated-input native simulation in physical source sector order work0/work1/data/boundary/output, using compiled field permutation rather than hidden physical movement, exact local/whole prefix. This is the alternate explicit boundary-track representation.

## Scope and verification

Eleven frozen new modules; all individually verified clean in pinned Lean 4.26.0 with pinned Mathlib and prior C1049/C1050 plus bridge755 C1051 dependencies. Exact source manifest supplied. Aggregate independent replay pending at freeze; no claim of full Paper II endpoint independence. Next boolComp route: actual normalized WRep of singleton Boolean via boolWord then wordComp, extract actual first append bit into finite control and produce genuine decision terminal after true normalized source outcome; ignore final marker, no source-clock enlargement.
