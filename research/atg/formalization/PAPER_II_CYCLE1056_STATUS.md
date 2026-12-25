# Paper II Cycle1056: genuine complete decision row and search output emitters

Ten new owner Lean4.26.0/pinned Mathlib modules, 31 printed theorem
declarations, actual compilation succeeded with no sorryAx or new
axioms. Exact axiom logs PAPER_II_CYCLE1056_AXIOMS.txt.

* TraceSectorEmit (5): actual physical finite search table scans
  flag/data cells and emits genuine one-hot virtual heads, two-bit
  work trits, or padded search-output bits; scan terminates on actual
  boundary trit, preserves both work tapes.
* TraceSectorLayout (4): output is exactly existing native wire layout.
* TraceInputHead (9): genuine actual physical input-head one-hot emitter
  uses unchanged scratch space beyond last packed boundary; rewinds
  and returns original source input head, emits h zeros, true,
  remaining zeros. Exact time 2(|X|+1)+4.
* TraceSectorMany (1): actual linked fixed multiple-sector scans.
* TraceRowHelpers (3): genuine fixed source-state header emission with
  arbitrary prior output, and linked actual sector return.
* TraceRowPrefix (1): full native state/input-head prefix segment
  from physical origin back to origin, preserving all cells/timer.
* TraceWorkFields (1): full native head/cell sequence for n≤5 actual
  work sectors, both passes return to physical origin.
* TraceDecisionRow (4): full actual decision wire-row emitter for the
  represented five-sector source configuration, exactly
  rowBits(encodeWire .decision ... c). Restores physical input and
  work heads, preserves both real work tapes and prior output.
* TraceScratchPreserve (2): actual native packed row edits preserve
  scratch boundary and contents outside all five source sectors.
* TraceSearchOutput (1): actual search-output length one-hot and padded
  output bits from physical append-buffer sector2; both passes preserve
  original timer/source and return physical head to origin.

The fixed chronological row-stream kernel is not closed yet: next
combine the search output segment with state/input/work2 to complete
search wire rows; initialize actual scratch, link these per-row
finite state regions before every genuine source transition, perform
exact inclusive original clock T+1 emissions including repeated
frozen terminal rows, and prove a fixed polynomial outer bound.
No invented histories or assumed row outputs. The complete decision
row emitter and scratch preservation are actual native results,
but no full trace producer or permit kernel asserted.

Owner cumulative Paper II declarations: 1378 (1347+31).
Exact SHA256 inventory:
202f8b65969408ef100e021432b8d7634120356a876af77221eb8ffb4a17e406  PaperIITraceSectorEmit.lean
b8ab8da6502f2892a64a1b34036cd3ef4ecacb05c99ac325e850462b2305a418  PaperIITraceSectorLayout.lean
b8cbf87f4165be7986bd9aec5e68b9d9ba26fe18384b6b12bbff5976a142afdf  PaperIITraceInputHead.lean
ce9465df6a26c6a106664698b6b702d684efc0bbc78f08a3986312e3ce509c17  PaperIITraceSectorMany.lean
954d5af9188f43a467316f1eff01dee2ca60e009b01b8bb1893b97ad9f1ddc6b  PaperIITraceRowHelpers.lean
96bc7b1865640e4d299c923e8051926cd9c9acb6cc760c3cd4166ea6a31c8a12  PaperIITraceRowPrefix.lean
62d2ec36b57559dd47da9bf235bf1c0ebd1e01638ca3b7fa4a053b34545f049b  PaperIITraceWorkFields.lean
e123234382a5dc5ec7a13dad489cc70eefca415d0c2571a4c4d2f4ec32d1a324  PaperIITraceDecisionRow.lean
936a73ae9fba53481d99de4364d5a3d0f19c6664fd594700e88349cb6877a3ec  PaperIITraceScratchPreserve.lean
93abb16d97d3ee16e0326e7a8be3fb048951a64f4c4afcd08e20520d7699b18d  PaperIITraceSearchOutput.lean
