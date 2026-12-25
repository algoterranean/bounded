# Cycle 1069 owner verification: conventional → native source simulation

All three actual finite-machine modules are compiled and frozen for independent replay.

- PaperIIConventionalNativeStacks.lean (10 printed proofs): four-track real stack layout, synchronized physical work heads at top, bottom marker blank at true origin, all nonempty PNP symbols encoded in nonblank trit pairs {1,2}². Exact push, pop, free/top scan, preserve and length invariants.
- PaperIIConventionalNativeController.lean (10 printed proofs): one literal finite legal native code for every fixed conventional PNP.TM.TM n, exact static state labels, all actual initialization, live and pending action tables and legality. Four fixed initializer states, 4n live and 16n continuation states, actual terminal tags q=4+20n and q+1. No extra live source tapes: four physical work tracks plus one unused blank.
- PaperIIConventionalNativeStackSteps.lean (7 printed proofs): each left/right conventional move uses exactly two native transitions (real pop and opposite-head advance, then real write of the stored pushed symbol); stay exactly one native transition. All actual source symbols, transition, writes, moves and terminal state tags have exact semantics. Generic step_sim gives the actual native iteration of one or two steps reaching embed T (PNP.TM.step M c) for every live conventional source configuration with both stack lengths strictly less than the supplied physical capacity T.

Total 27 printed owner-checked proofs; no nonstandard axiom or sorryAx. Initializer is separately owned by search758. Parent owns inductive source run, actual polynomial physical bound, first-terminal extraction and complete standard equivalence. No claim that that final integration is verified solely from these modules.
