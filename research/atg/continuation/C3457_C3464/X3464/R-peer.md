# Independent principal A3457 peer replay

Fresh Lean 4.26.0 -j1 using isolated /tmp/a3457-peer output and unchanged
checked imports. Principal new modules CountAll, RoundCount, RoundWalk
are replayed in order; only completed successful output counted below.
Source-level scope reviewed:
- countOutAll uses actual literal countOutD under PA expanded induction
  over arbitrary internal j≤r, same original packed W. It assumes
  WidthCtx, paid start+r≤T, output length≤T, and actual initial state15
  CountFrame; none is constructed here. countOutNext/countOutEnd
  distinguish r<mx from exhausted r=mx, with genuine state16 or native
  q terminal. No SAT semantic correctness follows from terminal q.
- RoundCount starts actual state13 ReboundFrame, uses metadata rewind
  and the preceding actual internal count, all within original paid
  horizon T and with specified physical output length out retained.
- RoundWalk's nextRoundPut combines nextRoundPositive with both
  metadata and merged-query sweeps, arbitrary actual K/U independent
  of original n/F, requires explicit gap d with succ(succ r)+d=succ mx
  plus r<mx, WidthCtx and paid horizon. Conclusion is actual CountFrame
  state28 in the same W, not proof of existence of all rows or later
  SAT-call sign. Correctly does not assert full older output content
  solely from retained length; that separate theorem is root's role.
- Additional stroke source appears as later author work. Its native
  controls test prepared actual source rows, not whole PA compiler
  correctness or complete subsequent query round.

Fresh final native replay is byte-identical: 198 prepared arbitrary
rounds, 33 terminal and 165 next-clause; 858 count prefixes, 4097 walk
moves, 6671 total physical elapsed. Additional 42 arbitrary stroke
paths, 1260 four-step states and 945 actual written stroke bits.
The initial pre-append native control log is retained separately for
audit history; final appended native log independently rerun as well.

Final verified result: all 30 final author manifest entries pass.
Three principal source modules freshly re-elaborated successfully,
10 principal checks total (CountAll4, RoundCount4, RoundWalk2),
0 axiom-free, ordinary foundations only, no sorryAx. Output matches
author logs byte for byte. Remaining 41 author principal checks
are hash-verified with author logs but not independently re-elaborated
in this peer task. Final native controls byte-identical; the earlier
one-line control log intentionally corresponds to the pre-append
stage and is not mistaken for final output. No author edits.
