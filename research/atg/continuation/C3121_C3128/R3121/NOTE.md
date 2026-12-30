# R3121 — smaller actual proof-bearing native preprocessor for arbitrary-width CNF cores

## Genuine expansion beyond R3105/R3113

A new serialized native routine accepts **any** raw CNF body F with each used variable name <m, for arbitrary physical width m≥2, not just two hardcoded width-two clauses. The retained canonical core is the original literal body plus a declaration clause (D_m=(x_{m-1}lor
eg x_{m-1})). This ensures exact witness width m even when body omits high names. The original unmodified body, including order, duplicate literals/clauses and empty clauses, is retained verbatim; no SAT oracle and no general equivalence normalization. Input physical grammar:

1. exact declaration (D_m) with positive then negative equal-width unary name runs;
2. physical tally of number c of body clauses: H0 repeated c times followed by H1, where H0=(x0,¬x0), H1=(¬x0,x0); both actual taut clauses;
3. exactly c ordinary native literal clauses F with variable names <m;
4. R3113 proof-bearing local gate chain with output z=m,m+1,..., inputs x0,x_(z−1), arbitrary binary truth tables. Each gate has H0/H1/Hnone proof header, all four truth rows and actual singleton unit if claim 0/1. Initial mode UNKNOWN (no inferred core implication); after a verified claimed unit, next mode KNOWN(c); after no claim UNKNOWN. Checked unit implication requires all rows when unknown, or rows with previous bit equal to prior verified unit when known.

This handles arbitrary body and **arbitrary-length** dependent gate padding with genuinely constrained outputs. E.g. first output constant1 with proof claim1, subsequent negation gate alternates unit0/unit1, actual nonconstant gate outputs forced by the previous unit. Arbitrary unconstrained truth tables permitted as before. The retained body may have any computational complexity. Source premise is exact syntactic protocol only; arbitrary RUP/ER certificates remain different checkers, not compiled here.

Define canonical key=(1,raw(D_m++F)) on exactly valid checked grammar; key=(0,original raw) otherwise. Tally header and proof suffix stripped iff fully checked; on rejected input restore literal identity (may be syntactically valid CNF but no checked alias). Actual original Q/Val always uses original raw and exact physical full assignment. Projection on accepted aliases takes first m bits; lift evaluates successive literal truth tables, preserving all retained coordinates. Every original satisfying assignment projects because D_m+F included; any core satisfying assignment satisfies taut count headers and by R3113 inductive mode proof all appended claimed outputs and full gate clauses; unique extension and exact right inverse. Identity transport is literal on off-grammar words. This additionally means an actual arbitrary original CNF may be framed by adding a width declaration and physical tally, but no claim that arbitrary source outputs arrive in this normalized grammar.

Lean WideProof3121 imports actual LocalProof3113/R3105/ROOT3103/PaperII. Six endpoints: arbitrary retained and counted formula width m, exact semantic equivalence after inserting tally headers, executable actual lift and project, historical markedVerifierGraph iff for arbitrary m and F satisfying width bound. The byte parser/state invariant is external proof, not verified general native program compilation in Lean.

## Smaller actual historical controller, precise elapsed

wide_alias.py compiles a 1438-state actual native finite control, less than R3113's restricted 3640 states because initial core-specific mode with two b values is unnecessary. Uses work tape0 for actual core key, tape1 unary current next-output name, tape2 unary remaining clause count. Tape3/4 untouched. Start emits tag1; width declaration raw copied, first unary run writes m counter symbols then adds one extra sentinel symbol (m+1 expected next-output name), second negative literal checks exact m-symbol run. Count header loops write one tape2 symbol per H0, H1 starts body. Core arbitrary native syntax token-by-token: each clause opens token0, each literal sign2/3 and 1..m token4 run followed by token5, clause ends token1; unary name checks via tape1 scans and rewind, body closure consumes one count cell. Copy retained raw exclusively. After zero remaining count, checked R3113 suffix reuses same unary counter and local prior-proof mode, now no b-specific decision. Valid finish emits no extra core (already copied); clear count/current counter heads to blank, rewind output key to first bit, original raw head at actual right end. On any malformed token/claim/unit or partial header, clear copied key back to left blank, rewind raw to actual left marker, emit tag0 and EVERY original bit, seek count and unary counter blanks and rewind output. Full original native record includes spent tapes; no erasure of raw/trace. All relevant tape heads current cells blank except actual key cell at handoff. Fixed guarded/malformed behavior respects original Q, not every nonrecognized raw is unsatisfiable.

Exact accepted elapsed after parsing declared/count/body core and just entering R3113 suffix at header boundary:
```
T_core = 8m+50+31c + Σ_{literal l in F}(4(name(l)+1)+7).
```
Derivation: start/tag and declaration consume 8m+25 ticks (two exact name-run parses, rewinds and extra count symbol); count header scan 24(c+1); body opening dispatcher + tokens start/end gives 7 per clause; literal sign/run/rewind gives 4(name+1)+7; final zero-count dispatch adds1. For k checked suffix gates, keys K=tag1+retained raw, exact remaining prelude time
```
T_suffix = Σ_{z=m}^{m+k−1}[34z+149+|H_claim|+1_claim(4z+17)]
           + m+k+|K|+6.
```
Each gate uses R3113 exact token, unary counter and unit parse counts (34z+149, optional 4z+17, header 24 or 33). Final checks 3 dispatches, scan m+k+1 unary counter to blank and output rewind |K|+1 = m+k+|K|+6. Physical raw length = |K|−1+24(c+1)+Σ[24z+120+|H_claim|+1_claim(3z+15)]. All exact formulas verified against actual phases for accepted controls, independent truth-table values. Fixed O(N) conservative uniform cap 30(N+20): each raw parse and unary counter scan charged to matched literal-name run or previously paid physical width declaration and gate growth; count scan paid by header; partial run at most current counter length, final cleanup/fallback rewind/copy/erase O(N). With actual q states router≤q+1, standard degree d=b+ceil(log₂(q+601))+2 (e.g. b=2) pays all physical runs. D3122 can use the paid retained core clause/name lengths and suffix claim-prefix sums as descriptor metadata; this is not arbitrary cheap history compression.

## Real hybrid fixture

Use width-three bodies A=(¬x0), B=(x0), C=empty body, same physical declaration. C canonical prefix of both A/B; dynamic router has private end for C and two-target blocks for A/B branch. Actual full code 1553 states, 49,815,583 literal encoded bits (all 1,509,516 dense row entries checked against exact pinned grammar). Actual W chooses proof-bearing unit1 constant-gate suffix depending on code activation or real prior elapsed; canonical retained body unchanged. F-mode B allocation preserves canonical A,C keys but creates valid actual challenge on earlier A NO; nonzero activation has no V-invalidity-preserving solution. Regenerate and abort at earliest actual failure, memo canonical A witness, patch A, checkpoint padded100. Next C passing NO and B failing NO; V-mode preserves actual C-invalidity via first bit zero and current B key on this passing prefix. Real post-patch received raw can change (including actual proof-bearing gate suffix and count header); every YES assignment reconstructed for exact original width. Final sign vector101, all real native Q pass. Complete Q physical first histories of exact new raw, no frozen packet. This instantiates ROOT3119 hybrid scheduler on actual arbitrary-width parser. It does not certify its source-resource inequality for arbitrary PV proofs.

Controls: 207 actual prelude checks (20 accepted/187 fallback, random arbitrary bodies at m=2..6 incl empty clauses, malformed units/width/truncation, all short raw words),496 real original Val/project/lift checks. Exact timing verified on each accepted fixture. Native hybrid 9 genuine Q. Source-specific fiber controls, actual raw and elapsed checked. No BRCP/PaidEscape/push.

Replay:
```sh
H="$PWD/../recovered-cache/unpacked/seven-2417/olean"
M=$(find "$PWD/.replication/mathlib4/.lake" -path '*/build/lib/lean' -type d|paste -sd:)
L=../toolchains/lean-4.26.0-linux/bin/lean
mkdir -p /tmp/r3121olean
LEAN_PATH="$H:$M" "$L" -j1 -o /tmp/r3121olean/FunctionalAlias3103.olean research/atg/continuation/C3097_C3104/ROOT3103/FunctionalAlias3103.lean
LEAN_PATH="/tmp/r3121olean:$H:$M" "$L" -j1 -o /tmp/r3121olean/ChainAlias3105.olean research/atg/continuation/C3105_C3112/R3105/ChainAlias3105.lean
LEAN_PATH="/tmp/r3121olean:$H:$M" "$L" -j1 -o /tmp/r3121olean/LocalProof3113.olean research/atg/continuation/C3113_C3120/R3113/LocalProof3113.lean
LEAN_PATH="/tmp/r3121olean:$H:$M" "$L" -j1 research/atg/continuation/C3121_C3128/R3121/WideProof3121.lean
python -u research/atg/continuation/C3121_C3128/R3121/controls.py
```

Final checks: six clean Lean prints (zero axiom-free, propext/Quot.sound only, no sorryAx). Hybrid F fiber all eight, previous-invalidity fiber singleton; later V fiber four, exact full-output rank3 (actual padded raw coordinate functions, not lower bound on arbitrary equality-fiber surrogates). Nine actual Q, early abort count1, padded signs100→101, actual first/pending raw lengths99/339/300, elapsed239/542/467. All final original Q accepted.
