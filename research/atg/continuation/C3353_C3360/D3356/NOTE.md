# D3356 — literal PA arithmetic interfaces for the rectangular query compiler

D3348 replaced target-state BFS with an explicit affine-count rectangular grammar for the actual original five-work → two-work QueryKernel. This cycle advances its object-language interpretation, in **every genuine ModelsPA A**, not standard Nat only. It imports the exact historical static code and rank machinery and literal PA semantics from the earlier checked chain.

## Verified literal source row decoder

`RowLiteral3356`: codeRowI and actionAtI are the **actual historical source** addresses. Literal PATerm rowT3356 computes q+1+r(b+22); actionT3356 adds b+2j. The range is guarded by the exact historical staticFormula, with its genuine rank witness R. sourceActionD3356 free variables [v,j,r,q,b,E] reads the two literal source bits and accepts exactly actual pairAtI. sourceDestD3356 free [z,r,q,b,E,R] enforces actual destRel3229: destination ≤q+1 and every one of b source row bits agrees with the actual rank word's z-th b-bit row. These are literal first-order PA formulas interpreted by feval, not arbitrary predicates.

**literalSourceRowTotal3356:** for each arbitrary internal r<972q of a valid historical decision static code, exactly one destination and exactly one value for each of its eleven action fields satisfy the respective literal formulas. Existing actualCodeDecode3229 supplies totality, now transported to literal compiler-input formulas. Six principal checked.

## Verified block and radix arithmetic

`BlockLiteral3356`: compact decimal coefficient PATerm generator with exact model numeral semantics. Coefficients 1,018,433 or 145,800 are not represented by million-deep syntax. Literal affine block (x = off(q)+local, local < size(q)) and fixed-base mixed-radix quotient/remainder DFormula have exact semantics. A genuine PA carrier has unique local offset for a given block under its interval guard, and unique quotient/remainder for every positive standard radix and arbitrary internal dividend, via actual PA division induction. Six principal checked.

`CoreBlocks3356`: exact 27 old block affine pairs from D3348 names(q); three side groups plus two arrival blocks and three finite cleanup blocks (total 86). Exact coefficient sum (1018433,72). The actual PA affine evaluation respects sums. By external finite induction over the 86 fixed tag blocks, arbitrary internal x below 1018433q+72 lies in a literal block DFormula with the exact internal local offset. No enumeration of x's internal initial segment, no standard-only arithmetic. The local offset is unique within a fixed selected block by BlockLiteral; this result does not separately state a global unique block-tag theorem. Five principal checked, one axiom-free.

## Actual choose-row source provenance

`ChooseRow3356`: literal chooseD3356 free [r,k,q,a] uniquely splits arbitrary internal choose-block index k into source-state s and accumulated 5-trit number t with radix 243, checks s<q and a<4, and computes r=(4s+a)243+t. Under k<243q and virtual symbol a<4, modelwise actualChooseRow3356 proves a unique literal r<972q. This can directly feed literalSourceRowTotal3356 to read the historical source row. Virtual side selection and all remaining tag transitions are separate. Three principal checked.

Total 20 clean principal checks, one axiom-free.

## Native cross-check

`controls.py` compares every affine entry of the literal old-block list with actual D3348 `names(q)` at seven q values, including q=2^40+1. Also verifies exact whole-core counts. For three physical source codes, checks all 5,832 actual choose dispatches over every source state, five-trit accumulator, and side/virtual-symbol case: originating row ordinal and actual destination/actions match the physical source bytes. No simulation result for arbitrary nonstandard traces is claimed from these finite controls.

## Scope

This still does not implement the full literal finite case dispatcher translating all core tags into actual target row bits (nor all wrapper tags, which A3353 tackles separately). The source windows, block tags and mixed-radix offsets are now literal PA arithmetic rather than hypothetical external FP oracles. Remaining bridge is full literal row destination/action formula, exact marked target code comprehension and search-static validation, then PA-model physical trace/cost simulation of arbitrary internal original source e. No two-sided D independence or original D↔PosFast(O) theorem is asserted.

Replay from bounded-repro root:
```sh
bash research/atg/continuation/C3353_C3360/D3356/replay.sh RowLiteral3356 BlockLiteral3356 CoreBlocks3356 ChooseRow3356
python research/atg/continuation/C3353_C3360/D3356/controls.py
```
Uses exact restored historical archives, checked earlier PA modules including the monolithic Narrow2645, and pinned Lean 4.26.0/mathlib. Object hashes recorded separately.
