# Cycle 1075 additional forward pumping components: exact factor and context interval shifts

All four modules owner PASS pinned Lean 4.26.0; 35 printed theorem axiom sets standard only, some axiom-free. Combined with same-cycle reverse grammar construction, my six modules contain 43 printed theorem reports. Independent replay queued.

- PaperIPumpingFactor1075: actual factor decomposition of nested parse spans via represented arithmetic `le_difference`; strict inner span (or endpoint proper nesting) yields positive v+y, outer bound gives v+x+y≤p. Exact endpoints/lengths and Factor. Pumped length groups as u+x+z+k(v+y), for k=suc t equals n+t(v+y), for zero equals u+x+z; positive inner span ensures positive pumped word.
- PaperIPumpingContextShift1075: for context copy j and r remaining inner copies, k=suc j+r. Exact left offset j*v; exact right offset j*v+r(v+y). Hole boundaries preserve precise increments v/y; enclosing and inner span formulas checked. Middle and suffix shift equations for positive k, actual bit correspondence under Repeat for context left/right, inner and outside fragments.
- PaperIPumpingRebase1075: generic additive offset Rebase between source and target anchors, existence, uniqueness, injectivity, order and strict equivalence, successor/adjacency, exact end and bounded offsets; actual bit transport for arbitrary literal repeated block and copy, even when k=0 deletion (no negative subtraction term).
- PaperIPumpingShiftOrder1075: exact mixed child split strictness for context nodes crossing hole, left or right common boundary shifted consistently; monotone nonnegative extra right flank shift and bounds.

These are actual represented V0 arithmetic and Repeat semantic components. They do not alone assert construction of the complete pumped parse tree, nor forward EXP→Full. Parent coordinating dense row placement and reconstruction.

Frozen hashes:
9412d3678fcff070e430a66eeff57d564e7373d924fd2af32b63c381e425c61f  PaperIPumpingFactor1075.lean
499df9e5faa095e2575a89e466048a39166731ec0b8f0c1e110dd2ebec0a09eb  PaperIPumpingContextShift1075.lean
9fa27313e38d1dcbf83db6191486c3bad042c21951e7b46378d832cf15d6ab7f  PaperIPumpingRebase1075.lean
477b51fe795dd4a217e817e01a0817d3991ca426cf5545417d6edf6926b3fed0  PaperIPumpingShiftOrder1075.lean
