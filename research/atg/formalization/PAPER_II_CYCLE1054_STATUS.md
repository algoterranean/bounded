# Paper II Cycle1054: actual unrestricted native table kernel CLOSED

Seven new Lean4.26.0/pinned Mathlib modules, 27 printed theorem
declarations. All actually compiled; no errors, sorryAx or new axioms.
Exact axioms in PAPER_II_CYCLE1054_AXIOMS.txt.

* PCMTablesCyclicTransfer (9): exact native linear phase-list floor
  invariance and one-step fork barrier, allowing actual linear phase
  runs to transfer unchanged into the cyclic table when endpoints
  avoid executing the two redirected fork states. No hidden history.
* PCMTablesBodyFull (1): full actual native body phase segment: source
  runs on current unary Ready track; actual packed output physical
  header/payload frame, physical return, clear consumed output and
  source work, Ready at same unary index. Time ≤
  n(40L+152)+36L+8|Y|+117.
* PCMTablesLoopFull (4): actual cyclic body/growth in one fixed native
  transition table, using the endpoint transfer. Real external input
  head determines exactly |X|+1 entries, genuine branch and backward
  jumps, accumulated output exact, all actual resets and growth.
  From empty unary Ready to final Ready and tail-start in time ≤
  (|X|+1)(40L²+250L+180) given actual terminating unary source runs.
* PCMTablesInit (3): actual fixed empty generator, packed initialization,
  reset, native external head advance; genuine empty unary Ready.
* PCMTablesTailFull (5): actual original-input rewind, exact native
  nested-marker emitter verified equal to earlier literal 36-row
  code, actual final outer marker and terminal acceptance in
  ≤2|X|+6 steps.
* PCMTablesNativeFull (3): **unrestricted table theorem proved**,
  table (f : Word→Word) (hf:WRep f) : WRep (tabulate f).
  Normalize existing ordinary WRep source to genuine logical TotalRaw
  exponent a; choose common L=(|X|+2)^(a+1) for each actual unary
  source; genuine single cyclic compiler ordinary outer exponent
  2(a+1)+16, real prefix/terminal history and exact encoded output.
  No assumed native table programming principle, no fake histories.
* PCMRemaining1054 (2): removes table from actual programming
  hypotheses; only verify, permit, produce remain explicit. Other
  source-model assumptions/PCM premise are not removed here. No
  unconditional conventional SAT/PV independence claim.

Owner cumulative Paper II checked declarations: 1289 (1262 through
Cycle1053 plus 27 here). Exact source SHA256:
d418ccded5fbc8839f76fdf36b8ad8ec8c95f3c65f5226f46e8e7798cdddf01f  PaperIIPCMTablesCyclicTransfer.lean
b0b95623b32da7a4a46978557f259aa9258ce2be6d54a0c8de09f77d76a839c3  PaperIIPCMTablesBodyFull.lean
9f804aa3e45def86ed312e02934c85a5ed52b19f1f99a566b1d849eabb39ef1e  PaperIIPCMTablesLoopFull.lean
976a76cf60e73ccd505bde54688bf1e8831ec032aedfc42ed5187e013c2aba32  PaperIIPCMTablesInit.lean
5f20c44f9e27879553a3ab8c1dfa23ee7adf02370d533e225fc50f7de7b83fb3  PaperIIPCMTablesTailFull.lean
fb9c79cca6979666833dff0e6903805092bca06f1c5ddeb708f9c1851dcaf27c  PaperIIPCMTablesNativeFull.lean
03053418e98287ffaf6dbd6809d5d8814ecff9bd60c89d1de56297a4a232024f  PaperIIPCMRemaining1054.lean
