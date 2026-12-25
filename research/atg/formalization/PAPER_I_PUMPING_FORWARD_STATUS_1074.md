# Rev941 Paper I thm:pump forward resource, Cycle1074
Actual bare V0 model with literal unary EXP (CN numerical exponentiation graph), no number-sort induction beyond existing bounded V0. All following theorems kernel checked Lean 4.26.0, pinned Mathlib:
- NumericCode1074 (10): strict/monotone numerical power graph values; actual remainder code prefix; appending a witnessed next power preserves every earlier bit and remainder; exact new bit and cap.
- NumericRec1074 (4): arbitrary fixed old-language bounded formula psi with current index, earlier numeric prefix and supplied free parameters is actually evaluated in a represented numeric code below 2^t. code_exists_sem is exact AST semantics; code_valid_extend and bounded_causal_numeric_recursion use actual bounded-number induction, not standard natural induction or assumed recurrence oracle.
- NumericRead1074 (5): actual numeric code bit-comprehension word, earlier prefix remainder agrees all earlier bits; every prior prefix exists and satisfies exact bounded rule.
- NumericMCV1074 (3): concrete paired monotone circuit rule and literal graph projection.
- EXPtoTV1074 (5): actual V0+literal EXP satisfies entire literal Cook–Nguyen TV0Axiom; genuine MCVP recurrence and actual represented output word. This is the exact model entailment, not an assumed generic machine collection.
- EXPtoRUN1074 (4): actual edge builder, rectangular MCVP projection, actual bounded onehot run induction for arbitrary represented deterministic DFA transition table.
- PowerPHP1074 (2): actual EXP implies RUN and ordinary PHP via already checked supplied counts/row-column counting.

Total seven immutable owner PASS modules and 33 distinct checked proofs, only foundational axioms. This substantially closes the manuscript forward direction's numerical recursion and pigeonhole paragraph (proof near lines 486-487). Still open forward proof obligations: actual parse-field bounded larger-span child transition relation, actual RUN instantiation and threshold halving/repeated-label argument, genuine factor spans and context copying/reindexing/pumped word/parse for every represented k. No claim that EXP⇒Full or exact iff is complete. Reverse bundle work separate owner direct756.
58e61f04ee381c9077ad50abf655a24c905ba1b2ab923bf5bb825e2860e9e9df  research/atg/formalization/PaperIPumpingNumericCode1074.lean
058f0ec56d8a809044a3cb1311f3c43a519ae9d21be9ffbeadeea352c37ddfe4  research/atg/formalization/PaperIPumpingNumericRec1074.lean
ba63b8886c0e62264258d6cafdc4eaeb7a2b552939f83a5d619d4ae0b73998dd  research/atg/formalization/PaperIPumpingNumericRead1074.lean
782cb502dd9520ecc1d5ea688167128488a9eb7f1a1a1f3d24ddc97e6d8165ed  research/atg/formalization/PaperIPumpingNumericMCV1074.lean
43251f8aa44116c3419dc8124f0898729712758432aa315a810b3f06d2f2d2b5  research/atg/formalization/PaperIPumpingEXPtoTV1074.lean
ca9b50fa2ae07492828334c9715c4a1cf7ac8ca20bfbee0eb027bd6eaace94e8  research/atg/formalization/PaperIPumpingEXPtoRUN1074.lean
b028ac4b994ee3df965b729c097c22cf66b5c315b473049519f2f4c8a6a311a5  research/atg/formalization/PaperIPumpingPowerPHP1074.lean
