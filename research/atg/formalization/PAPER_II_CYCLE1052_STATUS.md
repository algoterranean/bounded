# Paper II Cycle1052: actual table list encoding, output and fixed budget

After the cloud reset, exact Lean old dependencies rebuilt progressively.
Four new modules compiled with Lean4.26.0 / pinned Mathlib. 17 theorem
declarations printed, no sorryAx, no errors or new axioms.

- PaperIIPCMTablesEncoding.lean (4): exact existing ConePack list
  encoding decomposes into concatenated unary length-header / raw
  payload frames followed by n+1 nested true markers. Consequently the
  literal tabulate f x value (n=|x|+1 entries) has |x|+2 trailing true
  bits; no encoding substitution.
- PaperIIPCMTablesBudget.lean (3): fixed native WRep routine r
  provides each output's exact ordinary length bound, full table
  length ≤ 2((|x|+1)(|x|+2)^r.degree)+2(|x|+1)+1 and ≤
  (|x|+2)^(r.degree+4).
- PaperIIPCMTablesClockBound.lean (3): fixed arithmetic envelope for
  proposed repeated genuine source execution and physical reset/scans,
  single entry bounded by b^(2d+10) and whole batch by b^(2d+11);
  explicitly conditional on those named actual phase bounds.
- PaperIIPCMTablesTail.lean (7): actual literal legal 36-row native
  search table. Given physical input head at origin, emits precisely
  |x|+2 true bits in exactly |x|+2 steps, preserves both real physical
  work tapes and heads and any already emitted prefix, accepts at the
  real right sentinel. This emits all nested list markers directly
  from the physical input, not a supplied count. WRep's separate
  external marking bit still needs the outer final native append.

Uncompiled drafts preserved with .lean.draft suffix, excluded from
verified inventory: PCMTablesFrame (header/raw payload physical emitter),
PCMTablesRewind (physical rewind between frame passes), PCMTablesClear
(repeated sector reset clearing consumed output in addition to original
work), PCMTablesUnaryGrow (actual unary input increment). Cloud rebuild
had not restored their prior dependencies by the freeze. Next actual
cycle should compile these, then link the cyclic source/frame/reset/
increment controller and final suffix. Generic table WRep, prove/make
certificate operation, raw verify and permit remain independent
remaining native closure obligations. No source-model axiom closure or
independence conclusion added.

Cumulative owner Paper II verified theorem declarations 1213
(1196 through C1051 plus 17 here). Source SHA256:
87981d370a9b525c3dac5b5ffc211b5d81fd600f5ce60e4a1c001229b5c277df  PaperIIPCMTablesEncoding.lean
bf89e3d94e674a199bae184409dd3312d0ff1e17cec0823be506429e3721c306  PaperIIPCMTablesBudget.lean
bf662a641ba27112b0cc370f56f083220b580165c2c7b572e15b917f360d657d  PaperIIPCMTablesClockBound.lean
abd98a20ff9cd1c5a1fa279a1109fa0a07b4b7693e3fb6ed2b0749bd5f765e49  PaperIIPCMTablesTail.lean
