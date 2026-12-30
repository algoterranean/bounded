# X2464 independent replay and shadow controls

Fresh Lean 4.26.0 replay of all 12 ROOT2463 source modules and all four verified Z2459 source modules passed (16/16). Replay uses a distinct fresh olean directory, excludes the owner's ROOT2463 olean path, and rebuilds the local dependency chain topologically; preexisting historical and other researchers' audited dependencies are reused. This is not a full fresh build of the historical archive or Mathlib. Exact commands are in replay.sh and extra.sh. Source paths are hashed separately.

AllTheorems2464 explicitly prints every theorem declared in those 16 modules, including owner-unprinted auxiliary lemmas: 74 audited declarations, five axiom-free, no sorryAx; only standard propext, Classical.choice, Quot.sound appear across all audits. No custom axiom declarations, sorry or admit found in the audited source files. The two Z2459 draft files are intentionally excluded.

ShadowControls2464 independently checks actual native search and decision-shadow configuration trajectories with varied scanned input/work actions, four terminal behaviors, all Boolean inputs up to length three and nine bounds (0 through 8). All 540 combinations pass, with 2700 full prefix configuration comparisons and 540 final output/terminal acceptance comparisons. These executable controls are additional sanity checks, not substitutes for the universal kernel proofs.

Scope:
- BoundedHalt, SelectedStage, SmallTerminal, NativeData, GuardedLinked, BRCPData and ActualData correctly preserve conditional hypotheses. ActualManuscript discharges the compiler and representation conditions through checked G/R/D results, but still requires residual selector witness lifts and a genuine physically executing body with exact LocalExec/BadExec.
- The exact old zipper tape contracts are formally impossible; repaired tape-equivalence contracts and physical terminal-erasure component are verified. These do not provide the missing dynamic stage interpreter.
- SearchShadow, SearchShadowStep, SearchShadowRun and SearchShadowValue provide genuine search-mode to decision-mode semantic translation at an explicitly supplied paid bound. The uniform native serializer/output projector and physical paid bound/test loop are separate implementation obligations.
- No new I3/U2 independence theorem is claimed from the audited modules alone. No GitHub push or source mutation outside the audit directory.
