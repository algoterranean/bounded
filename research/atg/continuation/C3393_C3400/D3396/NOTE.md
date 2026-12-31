# D3396 — exact all static literal core destination ranges

The final remaining static row-validation case from D3388 is discharged by per-phase proofs, instead of a single large tactic branching across every phase. The proof is on the actual original D3364 literal dispatcher in arbitrary genuine PA models, not standard finite controls.

- StaticBase3396 (6): exact literal leaf/branch destination implications; actual PA st-index range from valid target block; zero-boundary state uses exact index equality even though source param is zero and target radix is one; finite read-track and read accumulator arithmetic.
- ReadA3396 (9, including peer A assistance): actual phases 00–04 and 06–09, with exact initialize/boundary/right/append/read/rewind/skip destinations. Write-set/marker arithmetic is not substituted by sampled data.
- ReadB3396 (3): actual phases 10–12, exact at/read-back/read-high physical destinations.
- WriteA3396 (7): actual phases 14–20, exact write find/skip/at/back/high/low/mark destinations including the actual source-action branch with its bounded 0..2 value.
- WriteB3396 (5): actual phases 21–25, exact movement/left clamp/set/after/rewind destination ranges. All local slot arithmetic is checked against actual slotCount3364 and source provenance retained.
- A3393 separately checked phase13 (last trit/read accumulator) in Read13Bound3393; dynamic choose5, finish26, outer arrival and cleanup already checked by A3393.

Each direct phase bound applies to evaluation of the concrete oldDispatch3364 literal body at valid current slot, physical trits and actual internal provenance. The destination value is ≤ successor of the actual affine core count (1018433q+72). Live destinations are proved below core count via actual stBound and valid target block, terminal signs via termBound. No code row oracle is assumed. Combined with D3388 actualGlobalPlan3388 (unique total) and A3385 actualCoreActions, these bounds discharge the last static destination-range premise of A3393's compileSourceStatic theorem. Static aggregation checked separately when all prerequisites present.

No claim that the actual constructed W_e search code executes the desired SAT witness algorithm in arbitrary PA models yet, or that it has the required polynomial elapsed time in all models. Physical compiler simulation, cost, original PA D↔PosFast(O), and independence remain open.

Replay from repository root with pinned Lean4.26 and exact prior caches:
```sh
bash research/atg/continuation/C3393_C3400/D3396/replay.sh StaticBase3396 ReadA3396 ReadB3396 WriteA3396 WriteB3396 AllStatic3396
```
Generated explicit phase source is final checked source; generator provided for convenience. A peer helped ReadA final tactic replay and phase13 in its separate role.
