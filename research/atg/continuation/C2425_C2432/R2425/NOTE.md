# R2425: native weak hierarchy I1 dependency checkpoint

## New kernel-verified native submodule

NativeOldTruth2425.lean imports the actual archived PaperINativeFormula, MonotoneTV0 and PaperIIIDeductiveLattice objects rebuilt in the shared source replay. It proves:

1. Exact old-term comparison between canonical standard finite strings and the historical raw-list model.
2. Bounded-matrix truth transfer for the full actual Formula grammar (including string equality; canonical subtype extensionality), not just a comparison of abstract truth predicates.
3. Standard canonical satisfaction of every universally interpreted old matrix that is standard-true in the historical list model.
4. Standard canonical satisfaction of TV0 with that entire old true bounded-matrix augmentation.
5. Extension of literal proof inclusion when the target theory contains all these old bounded facts.

All five theorem axiom prints completed on Lean 4.26.0 with only propext, Classical.choice and Quot.sound in the final log; no sorryAx. This extraction verifies the exact truth-augmentation transfer component and can be replayed without the very large native PCM closure. It does **not** assert that the PCM nonstandard model satisfies all old bounded truths by itself: that still uses the archived all_old_bounded_env coordinate theorem in the full native draft.

## I1 source and build status

NativeWeakIndependence.lean is a C2425 copy of R2417's source, now importing the checked NativeOldTruth2425 definitions and using its exact standard comparison in old_source_true_bounded. No archival source was changed. It continues to use the literal OrdinaryTDecFormula, actual Provable calculus, actual PCM/IO-US hypotheses and archived negative countermodel theorem and positive source composition. The intended result is independence of the precise conventional P vs NP terminal sentence for the explicitly covered proper weak chain(s), not arbitrary theories below PV1, nor full TV0.

The full I1 module could not yet elaborate: each of its six direct archive imports was still unavailable at the initial independent closure query. Frozen inventory computed the following missing transitive dependency counts (out of total local closure):

| Module | Missing | Total |
|---|---:|---:|
| PaperIHardProperUnion | 308 | 510 |
| PaperIOrdinaryPrimeStages | 216 | 407 |
| PaperIIOrdinaryOldTotal1070 | 901 | 1691 |
| PaperIISourceMCVP1070 | 70 | 163 |
| PaperIISourceOrdinaryTerminal1070 | 616 | 864 |
| PaperIIPCMIOUSActual1068 | 455 | 701 |

These are overlapping dependency sets, not additive. The last observed shared replay was near 799/1774 passes. No duplicate full build was launched. The new checked NativeOldTruth2425 file is separately reproducible with the existing shared archive and pinned Mathlib objects. The full native I1 proof remains pending kernel verification; no claim of seven-result completion.

## Replay

With the pinned Lean 4.26.0 binary and shared archive plus Mathlib paths in LEAN_PATH, compile NativeOldTruth2425.lean into a new olean directory, add that directory to LEAN_PATH, then compile NativeWeakIndependence.lean when the named archive inputs have rebuilt. The successful five-theorem source replay is preserved in old-truth.log.

No commit/push.
