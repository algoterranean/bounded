# Paper II Cycle1053: actual cyclic table controller and physical segments

Ten new Lean4.26.0 / pinned Mathlib modules, 49 separately printed theorem
declarations. Actual compilation succeeded, no errors, sorryAx or new
axioms. Exact printed axioms in PAPER_II_CYCLE1053_AXIOMS.txt.

- PCMTablesFrame (5): header/raw payload emitters read actual physical
  packed cells, unary header writes true for every actual data trit,
  then false separator; raw payload preserves bits; arbitrary existing
  output prefix preserved. Each mode takes 2m+1 real transitions.
- PCMTablesRewind (4): actual physical backward scan from arbitrary
  data cell to its sector boundary, preserves all cells and output;
  terminates in exact 2j+4 steps.
- PCMTablesClear (7): genuine native 51-state repeated reset, clears
  work sectors 0/1 AND consumed output sector4, preserves input/origin
  sectors2/3, resets all virtual head flags and actual packed head to
  origin in 20L+56 steps.
- PCMTablesUnaryGrow (10): actual one-work scan to next zero after i
  unary true bits, writes one physical trit2 and stops at that cell
  in 2i+6 steps; exact next unary word, all other sectors preserved.
- PCMTablesFrameFull (1): actual linear search phase-list segment
  links both frame modes, physical rewind and advance; emits exactly
  prior++frame(out), returns physical head to output sector boundary,
  ≤8m+13 steps, timer unchanged, arbitrary pre/post phases supported.
- PCMTablesCyclicLink (7): actual finite cyclic native search code,
  genuine branch reads physical input symbol at the end of a body
  (right sentinel selects tail, otherwise advances input head);
  genuine backward jump returns to body initial state. Ordinary
  fixed phase regions are exact, no runtime unrolling.
- PCMTablesCycleCount (7): given actual body and growth trajectories
  in this same cyclic native code, genuine input head guarantees exact
  indices i=0 through |X|, no omitted/extra iteration, exact accumulated
  frames and authentic time ≤|X|(U+V+2)+U+1.
- PCMTablesIterationReady (2): genuine clearing establishes exact
  ready input (no assumption of output blank), growth establishes
  next ready input with same work/origin/output sectors.
- PCMTablesBackMany (4): actual intermediate physical boundary return
  over n≤5 sectors; exact n(2L+6)+1 steps, all cells preserved.
- PCMTablesGrowFull (2): actual full linear native growth segment
  skip2, grow unary, rewind current sector, back2. From Ready at
  origin to Ready of next unary input and actual physical head origin
  in ≤8L+4i+35 steps, preserves true timer and prior output.

The previously drafted modules from Cycle1052 are all now checked.
The exact fixed cyclic code exists and its branch chronology is
checked, but the body and grow trace premises in cycleCount are not yet
fully instantiated in this code: FrameFull and GrowFull currently prove
actual linked linear segments. Next close the two ordinary-segment
transfers into cycle code away from fork/jump, link real source output
and clear body, initialize empty unary wire and external input head1,
and physically rewind original input for tail marker emission. Then
supply total fixed source bounds and WRep marker append. No claim that
unrestricted table, certificate producer, permit, or final conventional
SAT independence is proved.

Cumulative owner Paper II declarations: 1262 (1213 through Cycle1052
plus 49 here). Source exact SHA256 inventory:
7a43cc40ba9b50c24f2061afb2417b5721c7f8cdfe7990eb826a7d2d030dbc18  PaperIIPCMTablesFrame.lean
2861f7e1440cd762660439bc31c8d0ba33ac81e7cc1f34c7ac045f533ba7ca65  PaperIIPCMTablesRewind.lean
c851e89573fcd353fb5132e6713644fcdb7231f9772616c791686965bae3f056  PaperIIPCMTablesClear.lean
7ecf9181dc08a3fef3c439c5e77303a2badbb118ca3ba4fe8bf3857b016c36dc  PaperIIPCMTablesUnaryGrow.lean
8db598a2e4a6d47ceae00c959ba9583feb8f5b359c979f03b889f41f7b76b7af  PaperIIPCMTablesFrameFull.lean
aab303019a298d74db834a5df5624e6829d4db0616379ff117d2c228ab272f58  PaperIIPCMTablesCyclicLink.lean
e432cf2680b737bca8ffc954d695958e8fb579cbfe650d88f2f25f6d6a07a990  PaperIIPCMTablesCycleCount.lean
46c57a6c4c87e2117e4925a85a3f4f46dc2681b2ca4ee510a83b9f1e06e01035  PaperIIPCMTablesIterationReady.lean
38d4358ee63d6638fe66297902326742094f71d95caad04f8cf1eb7ba5cdf004  PaperIIPCMTablesBackMany.lean
6260146d78ecde538bb9009f235f48ef3470f4df583983e331e99e8d521508f1  PaperIIPCMTablesGrowFull.lean
