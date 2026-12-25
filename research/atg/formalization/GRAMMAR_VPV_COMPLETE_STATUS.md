# Cycle1041 — all four concrete formed names and exact source N_term

Seven new source modules and 57 audited theorems (8+9+11+13+9+3+4)
on the pinned Lean 4.26.0/Mathlib v4.26.0 chain; each compiled clean
individually. Final replay is in GRAMMAR_VPV_COMPLETE_AXIOMS.txt.
No custom axioms or sorryAx.

## All concrete algorithm formation codes now closed

GrammarVPVFormedProjection (8): actual intrinsic CN finite bounded
comprehension loops produce the terminal and binary relation arrays
directly from the actual physically marked grammar records. Uses
formed saturated MSB fields with requested names below the actual
q, exact record tag and terminal bit, actual pair-address injectivity.
terminalArray_match, binaryArray_match and formedRuleRelation prove
exact actual ordinary rule-list relations for the successfully decoded
grammar, including duplicates and independent terminal/binary queries.

GrammarVPVFormedExtract (9): concrete formed first-false header count,
actual width term, bounded rule-count extraction from physical length
equation, and formed epsilon flag; input marked word length minus
one is an actual predecessor/length term. q_code_exact, w_term_exact,
m_code_exact and e_code_exact prove the standard header values of
every actual valid raw grammar (no malformed input correctness
claim needed for these extractors, which are protected by validCode).

GrammarVPVFormedRawCYK (11): actual intrinsic CN code rawCYKCode
composes the COMPLETE formed raw validity test, header extraction,
both physical formed relation arrays, concrete formed complete CYK
recursion and root read. Exact malformed decoder rejection, unmarked
empty string rejection, actual marked empty word epsilon branch,
and nonempty root equivalence using genuine ordinary Derive.
rawCYKCode_correct proves pointwise equality to the actual executable
cyk decision for EVERY pair of canonical raw strings G,F, with
no added premise. All four named functions (valid, marked, cyk,
power2Raw) and the constant one now have explicit finite intrinsic
CN formation codes and exact verified standard agreement.

## Exact fully formed closed source and two-sided nonproof

GrammarVPVAllFormedNamed (13): actual literal CFormula syntax for
full quantification over intrinsic CMatrix/CCode terms. Concrete
formedSourceNterm uses only the five explicit formed codes, not
arbitrary Op leaves. SameRun standard and actual cut substitution
theorems establish exact equivalence to the former executable
named N_term in both models. formedSource_realization proves the
literal source syntax maps exactly to the formed-name closed sentence.
formedSource_std and formedSource_cut_false prove opposite truth
profiles in the same genuine standard and cut models already known
to satisfy CodedVPV. formedSource_independent proves no derivation
of either side in the actual checked sorted classical LK calculus
with actual code-generated VPV axioms. No concrete Cobham formation
existence or proof-soundness hypothesis remains.

GrammarVPVCodedSubstitution (9): actual capture-avoiding source
formation term and open/full-formula substitutions, typed lifting
under quantifiers, weakening and instantiation; exact commutation
of realization with the checked target substitution.

GrammarVPVCodedSourceLK (3): genuine classical source sequent
calculus directly over the formed source syntax (not arbitrary
expanded Ops), structural, cut, implication, quantifiers, equality,
and explicit formed-term universal source axiom substitutions with
a realization match. Proves source rule translation to the checked
target LK, and formed_syntactic_source_independent for the exact
closed intrinsic source formula. No soundness hypothesis.

GrammarVPVUniversalSourceLK (4): stronger arbitrary literal source
universal axiom theory, with direct formed source substitutions
and no realization-match premise in its axiom rule. Actual standard
and cut models satisfy every standard-true literal universal source
axiom set; source inference translation checked. universal_source_independent
proves both directions impossible for ANY such theory. This cleanly
handles differing equivalent literal formulations of the published
universal axioms (such as syntactically expanded base terms, rather
than the VPVExpanded semantic-operation abbreviations).

## Scope

The previous external concrete Cobham-code naming obligation from
Cycles1037–1040 is discharged: actual intrinsic formation trees
are supplied, not merely an external theorem of existence. The
literal source sentence and source proof calculus are checked
directly. The published Cook–Nguyen definition correspondence is
via Chapter 8 Definition 8.1/8.2 and Chapter 5 equations 5.37–5.41;
Chapter 8.1 (8.1),(8.2). The actual finite intrinsic formation grammar,
all defining axiom families and two model interpretations were
checked in Cycles1038–1039. The printed textbook LK2 uses different
surface connectives and variable conventions; no byte-level parser
or proof-code equivalence for that edition is claimed. The source
calculus here is standard classical implication/falsum/universal
two-sorted sequent logic with explicit equality replacement. In
particular the universal-source theorem applies directly to any
literal standard-true universal axiomatization in this actual
CN formed source language. This is Paper I selected VPV N_term,
not binary PV1, not every language encoding, not P≠NP.

Primary source: Cook and Nguyen, Logical Foundations of Proof Complexity,
§8.1 Definitions 8.1–8.2 and §5.6 equations 5.37–5.41.
https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=186

## Reproduce

After full Cycle1040 GrammarVPVFormedValid:
    for m in GrammarVPVFormedProjection GrammarVPVFormedExtract GrammarVPVFormedRawCYK GrammarVPVAllFormedNamed GrammarVPVCodedSubstitution GrammarVPVCodedSourceLK GrammarVPVUniversalSourceLK; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean"
    done

3243fede84e1acc365e7a27ee9cc001b674abba2b049282eba84f406d9930009  research/atg/formalization/GrammarVPVFormedProjection.lean
8d73f79f72d61e0f4d60e4dd8c2865ac3279c006073101acdf6e3f0fd8cc83f0  research/atg/formalization/GrammarVPVFormedExtract.lean
8024388c16ac75ec1de6a3ba370e8d93cec2841f03ba174158d2100437b81baa  research/atg/formalization/GrammarVPVFormedRawCYK.lean
109d5bb2cf703ca313e17acf37d753356b9b58ce7160708f9df17b327c95820b  research/atg/formalization/GrammarVPVAllFormedNamed.lean
40c8109d5bc63778482da7d8f09c33b0a25dbcd96ccbd93ff2d6c1244fa5c72f  research/atg/formalization/GrammarVPVCodedSubstitution.lean
426210c9d5c855571810733d93e06645d802054e8d069e2292391b2ceabe6a98  research/atg/formalization/GrammarVPVCodedSourceLK.lean
540c14e72929f29adb61e278614e51c48a2961cc120da8fb8b0dbdc59dfe404d  research/atg/formalization/GrammarVPVUniversalSourceLK.lean
