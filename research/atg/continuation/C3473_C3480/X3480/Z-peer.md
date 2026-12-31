# Independent Z peer audit, ROOT3479 selected payment theorems

Fresh pinned Lean replay of WrapperBound3479 and PaidRound3479 into
separate /tmp output path, sequential -j1, using existing checked
historical dependencies. Both passed: 7+2 = 9 principal checks (0
axiom-free, no sorryAx; two use only propext). Author source untouched.

Mathematical scope: unitCap is 3*mx+12 for v<mx; queryCap
K0+r*unitCap controls actual appended raw lengths. Uniform bound
wrapperCap = 2mx + 2 queryCap(K0,mx,mx) +9mx+35 follows exact local
state13-to-state67 time. totalPotentialStep explicitly assumes the
actual elapsed following phase spent<=coreCost; it does not prove
termination or a uniform core time, nor costs of an unbuilt return
phase. paidRoundChild uses a paid actual wrapper history with source
static/WidthCtx, genuine rebound state13, metadata gap and tape/time
bounds; returns actual state67 numerical negative child, same
grammar max and exact historical verifier relation, plus updated
query-cap bound. No source decision computation, correctness or
global SAT conclusion follows merely from these cap inequalities.

Native flip_controls replay byte-identical: 72 independently prepared
state24-to-state13 physical paths, 19,530 steps, 828 old output bits,
9,441 exact query bits; these validate only the included finite paths.
Other native controls replay PASS byte-identical: 45 prepared round
families, 360 physical wrapper calls, 135,020 wrapper rows, 1,680
retained old output bits, 58,750 exact query bits, 855 actual terminal
metadata moves. These are prepared independent states with arbitrary
query bytes; no full source+return loop execution theorem.
Final manifest of ROOT was pending at this audit snapshot; exact
selected source/native hashes are independently recorded.
