# L3013 — all actual state-6 increment branches in PA

L3005 verified original dynStep at every true-carry prefix row in a single packed W. This loop closes both remaining digit cases **locally in the actual historical machine**. For fixed state6, scan input a<4 and arbitrary first work digit w<3, with four inactive work digits zero, the actual row index is 6*972+a*243+w*81. The selected actual native code row is:

|digit|destination|first work write|input move|first work move|
|---|---:|---:|---:|---:|
|blank 0|67 NO|0|hold 1|hold 1|
|false 1|2 rewind|2 true|hold 1|left 0|
|true 2|6 carry|1 false|hold 1|right 2|

All four other tapes write blank and hold. BranchTable3013 proves these rows from symbolic projection of the original PCM code, not from an externally specified new table. BranchPhysical3013 proves actual internal scan offset and modelwise action bits/destination rank using the same embedded nativeWord and physically retained 476-bit rank header. 

FalseTape3013 derives the exact live workUpdate for first zero: the cleared lower prefix and PA ripple theorem imply unchanged trits away from the head, valid false digit read and new true write, with successor assignment x+1 and cursor reset to zero. Overflow reads the actual blank beyond assignment, writes blank and preserves every cell. The arbitrary model numerical type is never assumed standard.

BranchStep3013 integrates each selected physical state6 row into actual historical dynStep (all 5 tapes, input, state/rank and correct head moves). FinishStep3013 instantiates the full transition at first-zero false digit (state 2, left physical head, successor assignment) and overflow (state 67 NO, head hold and unchanged tape). Premises specify both rows' actual physical fields of the **same** W, rank header, bounded head and actual linked tapes, not a new abstract machine. Unlike L3005's true segment theorem, this loop has not yet built the final distinct row fields jointly with all earlier rows; next loop should construct piecewise literal row rules. FreeHead3013 permits arbitrary explicit first head location (including zero), with exact state/input/head partition and no overlap, so the forthcoming physical terminal grid can specify a head independently of the tape cursor.

No initialization, rewind or parser/Val full trace, full PA W or ordinary P vs NP independence claim. 

AnyRow3013 also proves symbolic exact selected row for EVERY live state s<66, all a<4 and w<3 (inactive tape scan digits zero), and three actual rewind instructions: blank state2 exits to state3 and holds; false/true preserve trit and move left in state2. These are exact native table endpoints only, not yet full rewind dynStep integration.

25 principal Lean axiom audits across seven modules, 4 axiom-free, no sorryAx. Replay: replay.sh BranchTable3013 BranchPhysical3013 FalseTape3013 BranchStep3013 FinishStep3013 FreeHead3013 AnyRow3013.
