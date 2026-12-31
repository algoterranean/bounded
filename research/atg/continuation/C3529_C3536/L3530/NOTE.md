# L3530 — Actual paid cap envelope and complete paid candidate test

All results concern the historical mathematical finite transition system and its literal arbitrary-PA physical trace semantics. As before, a genuine supplied `PrefixGood3253` history, sufficient represented horizon and explicit finite table row certificates are required. No global actual history is assumed to exist merely from these phase theorems.

* `PaidCap3530.paidRowExact3530` gives exact physical elapsed time (2L+3). `paidCap3530` joins the separately verified actual seek, burn and return into one physical execution from state8 to state14. For total cap (s), positive remaining (r=\mathrm{pred}+1), and (L+r=s), it verifies the exact selected seek frame, exact post-burn tape with remaining pred, and final cap marker/head at seal14. Actual spent cap (r=0) takes (s+2) physical rows to status5 with the unchanged cap tape (not the global NO).
* `CapPrefix3530`: exposes any represented prefix row from the already checked physical left/right cap scans. This is the source for actual intermediate state/input facts used in more than a local-step proof.
* `CapEnvelope3530`: arbitrary represented cap segment in a fixed state preserves full physical candidate and width tapes and both cursors. `paidOther3530` joins this through the full actual paid seek, burn and return; every intermediate state is obtained from literal cap prefix induction, no future candidate or measured-width frame is supplied.
* `PaidTest3530.paidTest3530`: **one complete actual paid test from state8**, with positive represented cap count, arbitrary marked candidate width and prior input address, and legal nonempty raw formula. The cap burns one slot, both other tapes are preserved to the derived physical seal14 frame, the measured width and its cursor are unchanged at seal14, and the actual historical verifier returns YES exactly for original `GlobalRawVerifier`, otherwise carry22/head1, maintaining the complete original candidate tape. No seal frame is assumed; it follows from the actual cap envelope. Scope: paid cap proof retains cap/width at seal; verifier result preserves candidate tape, not the cap/width semantic postcondition at the output. That extra verifier-output envelope and first-exit characterization need further work.
* `FlagRow3530`, `FlagSyntax3530`, `FlagSegment3530`: the actual selected flag0 cell and head have literal PA syntax and exact arbitrary represented quiet-segment induction. The checked `spentFlag3530` uses actual seek prefix states to prove flag0 remains zero through the entire spent-cap trajectory (including the transition into status5), distinguishing continuation from last-candidate exhaustion flag1.

## Native actual mathematical controls

Ran 1,794 complete arbitrary cap-phase cases with paid counts and consumed suffix, candidate width, prior input address, measured tape and flag: 1,656 paid and 138 spent, 31,188 actual physical rows, exact cap counts and elapsed transitions, other tapes/cursors unchanged. Also 650 complete *bounded fallback stages* with arbitrary paid budgets and raw/grammar inputs: 205 YES, 57 all candidates exhausted (status1 reaches global NO), 388 cap spent (status0), 7,949 physically tested candidate ordinals, 507,315 physical rows. The tests check that each actual seal row is one paid ordinal in order, first YES is minimal, status0 means precisely the paid count tested but not necessarily all widths, and status1 implies the full marked candidate range was tested. These are standard finite controls; not a global arbitrary-model theorem.

## Remaining

The full internal candidate enumeration induction requires actual first-exit test result and measured/cap/flag transport all the way through the verifier, complete growth/overflow invariants (same-width and its unused blank tail now checked), then a single literal PA invariant over ordinal stage count and cap (and global history existence/termination runtime bounds). The prior last-candidate NO theorem L3514 and numerical ordinal theorem L3498 do not by themselves prove all previous candidates were physically tested. No new PA independence or ordinary D/PosFast equivalence asserted.

No commit/push.

Replay from repo root:
```sh
bash research/atg/continuation/C3529_C3536/L3530/replay.sh PaidCap3530 CapPrefix3530 CapEnvelope3530 PaidTest3530 FlagRow3530 FlagSyntax3530 FlagSegment3530 SpentEnvelope3530 PaidFlag3530 AdvanceEnvelope3530 AdvanceFull3530
python research/atg/continuation/C3529_C3536/L3530/controls.py
```
