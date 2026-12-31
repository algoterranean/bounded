# L3538 — Actual least verifier exit, quiet tapes, and terminal persistence

Results concern the historical mathematical finite transition system arithmetized in PA. All arbitrary-model physical theorems use the same genuine supplied `PrefixGood3253` history with sufficient represented horizon and explicit concrete finite-row certificates, not an assumed global history.

* `QuietTapeRow3538`: arbitrary one of the five actual work tapes, selected standard row, write echo and optionally stationary head. Derives equality of all physical cell bits and requested head preservation from actual selected scan/read and physical work update.
* `QuietTapeSyntax3538`: literal arithmetic addresses for arbitrary standard tape index and exact PA formula for the full physical quiet tape invariant, with optional fixed head. `QuietTapeSegment3538.quietTapeSegment3538` proves this over arbitrary represented length by literal PA induction. `quietFirstExit3538` supplies actual intermediate test states from finite-state closure up to first exit. `leastExit3538` expresses physical state-set occurrence as a literal arithmetic formula and applies PA least-number principle.
* `FirstExit3538.firstExitEnvelope3538`: given state-set membership at old post-seal scanner entry and a genuinely later exit within the actual represented horizon, derives literal least exit and preserves flag0, candidate2, measured-width3 and cap4 tape cells through that first exit, including the exiting transition; width/cap/flag heads stay, candidate head can traverse. No future frames or per-row state assumptions. The existence premise means a later exit at start+L, not an arbitrary earlier recorded carry.
* `FirstExitSemantic3538`: exact transport of paired trits into literal historical witness tape, unused blank tail, cap tape/count, measured width tape, and actual zero flag. The corresponding first-exit semantic theorem returns all these invariants and three stationary heads at the derived least actual state exit, under the same explicit ordered later exit premise. Candidate head is not classified there.
* `FrozenExit3538`: extends actual terminal row freeze to arbitrary represented distance (`terminalPersistsAll3538`), not merely external finite induction; actual global YES cannot precede later live state. Given an actual later CARRY22 (ordered in same trace), first exit among CARRY22 and YES cannot be YES (`invalidFirstExit3538`). This is one-sided and does **not** infer that valid candidate cannot have an earlier CARRY. Root's independent crop endpoint work addresses first global terminal YES; no duplication.
* `OldTestStates3538`: exact 173-state historical post-seal scanner family generated from physical table labels, excludes seal14 (a marker write), includes left16 entry, excludes carry22 and YES2202; every state <2202, mechanically checked.
* `GrowthEnvelope3538.growWidthFull3538`: **complete actual growth envelope** from rejected all-one width w<n to next marked zero-payload candidate of width w+1, state8 in exactly w+3 physical rows. Full measured-width tape and exact incremented width cursor retained; unused blank tail beyond new marker preserved. Composes literal carry, actual width overflow row, physical growth and complete selected-work transport, no future frames or assumed blank next marker cell (derived from prior blank tail).

## Native mathematical controls

All 168,156 actual literal rows of the 173-state historical scanner family: every destination inside the family or CARRY22/YES2202, all five physical work symbols echoed, noncandidate heads stationary. 1,200 arbitrary actual post-seal first-exit executions at varying raw inputs, width, prior input position: 18 YES, 1,182 CARRY, 86,508 physical rows, actual first-exit classification versus independent historical raw verifier and exact entire candidate/other tapes. These are standard finite controls, not proofs about arbitrary PA histories.

## Remaining work and limitations

Prior `completeTest3522` gives an actual eventual legal-input outcome with upper time bound but its type does not export *lower bound* on exit row or first-exit guarantee. Thus the new first-exit envelope requires an explicit ordered future exit; the invalid first-exit sign theorem is conditional on an ordered later actual carry witness. Need strengthen previous PA clause and outer schedule invariant to track actual intermediate row order/no early exit. Full valid-candidate first-CARRY exclusion is not settled. Further propagate all semantic envelope facts through verifier enter/exit, complete boundary including physical flags/cap after every test (candidate, measured-width and blank-tail growth/same-width now checked), then genuine PA ordinal-stage induction and global history. No full solver or PA independence result claimed.

No commit/push.

Replay from repo root:
```sh
bash research/atg/continuation/C3537_C3544/L3538/replay.sh QuietTapeRow3538 QuietTapeSyntax3538 QuietTapeSegment3538 FirstExit3538 FrozenExit3538 OldTestStates3538 GrowthEnvelope3538 FirstExitSemantic3538
python research/atg/continuation/C3537_C3544/L3538/controls.py
```

An uncompiled duplicate least-global-YES terminal helper was set aside at `/tmp/L3538-drafts/LeastTerminal3538.lean.draft` because root's independently verified crop endpoint supersedes it; excluded from role inventory.
