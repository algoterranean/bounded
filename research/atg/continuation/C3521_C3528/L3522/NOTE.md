# L3522 — Arbitrary marked-candidate test entry and actual cap rows

The theorems concern the historical mathematical finite transition system arithmetized in PA, with the actual paired trit, input and work row semantics. All arbitrary-model phase theorems require a supplied genuine `PrefixGood3253` history, sufficient represented horizon and explicit finite table row certificates. They do not assume future per-row frames.

* `InputSyntax3522`, `InputRewind3522`: generalize the previous input rewind from the raw right boundary to **any represented prior input head address** (p\le n+1). Explicit literal arithmetic DFormula with (k+h=p), actual state18 stepping left, preserving left marker, then actual state20 with input head1 in (p+1) physical transitions. Uses ordinary PA induction, including nonstandard lengths.
* `Seal3522.sealAny3522`: at state14 with any marked physical candidate of width (w), actual seal14→16 followed by the exact internal candidate-left scan and origin marker exit gives state18 after (w+2) physical transitions; the candidate tape echoes in full and input is stationary. `rewindEcho3522` composes the generalized input rewind with actual complete candidate tape echo.
* `CompleteTest3522.completeTest3522`: **actual whole historical legal nonempty test from seal state14**, starting from any represented candidate width and prior input position (p). Exact entry at state20 and first token after (w+p+3) rows; then the previously checked historical `legalCandidate3490` returns a YES iff original `GlobalRawVerifier`, otherwise carry22/head1, preserving the complete original candidate tape. Its returned row is within the explicit represented horizon bound (w+p+3+10m+1) from the seal row ((m) is raw token count, (n=3m)). This is not a new proof of independent global record existence; grammar premise is legal nonempty.
* `CapRow3522`: actual old cap row semantics and complete cell/head effects generalized from the raw right boundary to any actual input address; input stays stationary.
* `CapScanSyntax3522`, `CapScan3522`: exact literal tape4 physical addresses and a PA formula for arbitrary internal left/right zero scanning, with head arithmetic and entire cap tape echo. The checked `capScanAll3522` handles an arbitrary internal scan of paid length, given zero cells on the actual origin tape along that arithmetic address range and the fixed-row certificates. No intermediate frames are assumed.

## Native mathematical controls

The actual integrated historical finite table was exercised on 1,000 arbitrary prior input positions and candidate widths (legal CNFs and arbitrary raw strings). Exact physical seal/left/input rewind entry cost and complete test result/tape verified; 18 YES, 63,131 total physical rows including 34,660 entry rows. Additional 624 arbitrary cap total/remaining counts and candidate widths/positions: 546 actual paid stages reach seal with exactly one fewer paid slot, 78 spent stages reach status0, 6,708 physical rows. The observed arbitrary cap paid duration (2(s-r)+3) for cap size (s) and remaining (r>0), spent duration (s+2) for (r=0), are finite controls, not alone arbitrary-PA proofs.

## Remaining obligations

Compose the checked general cap seek, pivot, and return in arbitrary PA, prove the spent-cap path, transport candidate tape and width/head through true full cap phases, prove the exact candidate enumeration across each actual test/carry/growth boundary, including both malformed and empty input where appropriate, and construct a genuine global internal history and termination/runtime bound. L3514 established final NO from the last rejected candidate, while the prior ordinal theorem L3498 is arithmetic and does not by itself show all preceding candidates were actually tested. No full O/D/PosFast equivalence or PA independence obtained.

No commit/push.

Replay from repo root:
```sh
bash research/atg/continuation/C3521_C3528/L3522/replay.sh InputSyntax3522 InputRewind3522 Seal3522 CompleteTest3522 CapRow3522 CapScanSyntax3522 CapScan3522 CapConsume3522 CapPaid3522 CapReturn3522
python research/atg/continuation/C3521_C3528/L3522/controls.py
```
