# A3353 — literal PA word packaging for the rectangular compiler

The A3345 compiler supplies ordinary primitive-recursive rectangular row logic. This cycle makes the **target literal historical TWO-work code packaging** explicit in the actual arbitrary-model PA Lean machinery, not merely a Nat serializer. It uses the previously proved markedRowGrid2965 and actual_marked_comprehension, with the real PA carrier, Peano axioms/induction and physical marked words. All dimensions are internal, potentially nonstandard.

## Rank prefix and actual ordinal bits

RankCells3353.rankCellD is a concrete DFormula, free variables [MSB index j, row ordinal z, width b]. It says that for some k, succ(j+k)=b and bitD(z,k). rankCellExact proves the literal internal semantics, with the actual PA numeric-string bit, not external Bool lists. rankedWord uses the actual marked row-grid theorem with base0, count q+2 and width b, to construct one actual rank word R of length succ((q+2)b) whose every paid bit at position zb+j is exactly the MSB-first bit of numeric ordinal z. The extra last marker is permitted by rankFormula, whose prefix length requirement is only a lower bound.

rankWordValid proves the actual L3229 RankLocal3229 relation for this exact constructed R from the ordinary internal numeric bit conditions: first row zero, final row top bit one, and every adjacent ordinal increment has a unique-position pivot satisfying the historical prefix/suffix bit polarities. It does not assume the existence of any rank word or its representation as a standard finite list. The rank-word existence and bit equality are unconditional in full PA models. The arithmetic successor pivot theorem for *arbitrary internal* numeric z remains the principal rank-validity obligation. Externally it follows by parity decomposition z=2h+r, r∈{0,1}, using internal induction on the width b: when r=0 successor changes bit0 from0 to1 with common higher quotient; when r=1 it changes low bit1 to0 and invokes the smaller-width carry theorem on h. No overflow because z+1 fits b. This proof needs its literal PA induction formula and quotient/bit lemmas; not yet a compiled theorem.

## Search-mode literal code packing

SearchPack3353 uses an arbitrary **literal** DFormula f with free variables [within-row bit j, physical row r, parameter environment ρ], whose first common parameter is q for unary header construction. The hypotheses are the exact row field semantics: each ordinal r<36q supplies a destination z≤q+1, and f's first b bits coincide with that ordinal's rank row; for each of six action fields its two f-bits are not both one. From actual rank validity and these local bit bounds, literalSearchPack constructs a single genuine marked historical search code W with:

    length W = succ(q+1 + 36q(b+12))
    Eval actual_PA_words (...) (staticFormula .search)
    every actual row bit at q+1+r(b+12)+j agrees with f's internal evaluation.

The unary header DFormula is literally (j≠q) on j<q+1, giving q ones and trailing zero. The marker is supplied by actual comprehension; no phantom extra payment and no decision-mode confusion. Destination and action field address bounds are checked in arbitrary PA. rankFormula is included through its exact historical rename-to-R rule. The actual fullCodeFormula .search contains the destination-rank comparisons and all six trit exclusions.

The hypotheses concern row-formula values (not existence of the output code or of its physical rows). D3356 constructs actual source-row field formulas and mixed-radix blocks; the complete A3345/D3348 literal target dispatcher f and proof that it satisfies these local conditions remain separate. This theorem is an actual internal code-building/validation lemma, not proof that the compiled witness machine halts or simulates a nonstandard original code. No P vs NP independence result.

## Replay

From repo root use the pinned Lean toolchain, restored historical and role objects plus Mathlib:
    bash research/atg/continuation/C3353_C3360/A3353/replay.sh RankCells3353 SearchPack3353 RankEnds3353

Only final passing modules are included in the manifest and counts.

Next verification step for the missing pivot: use a literal PA predicate for "both z and succ z have zero iterated-half quotient after b shifts" (existing divRel formula, hence not a new exponentiation axiom) and express the low-index increment relation via bitD. Existing prepend_bit_zero and prepend_bit_succ are already all-model exact for 2x+r. Full PA induction on b, universally quantifying z in the induction formula, then proves the low-index increment relation. At b=0 no successor fits. At b+1, decompose z=2h+r by PA division; if r=0 choose low pivot0 and identical higher bits, if r=1 apply induction on h (succ z=2(succ h)) and shift its pivot by1. Translate the low-index pivot through succ(j+k)=b. Show z≤q implies succ z fits at b=length(q+1) by half monotonicity. This proof plan pinpoints the arithmetic proof, without assuming arbitrary semantic induction on a Lean Prop.

RankEnds3353 now discharges the first and final numeric rank conditions in arbitrary PA too: zeroBitAll is literal all-internal zero-number bit falsity from div_zero_all and the actual remainder law; numericRankZero transfers it to the MSB-indexed rank predicate; numericRankTop chooses actual b=length(succ q)>0 and proves the last rank row leading1 via actual_last_bit. Only the adjacent internal numeric successor carry remains among the rank arithmetic hypotheses.

Final check: RankCells3353 3, SearchPack3353 4, RankEnds3353 3 = **10 clean named Lean endpoints**, ordinary standard Lean axioms only, no sorryAx. No additional native standard fixtures needed for this literal all-model packing work.
