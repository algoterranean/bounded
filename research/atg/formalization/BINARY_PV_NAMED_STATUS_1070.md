# Cycle 1070: actual named binary grammar theorem complete
Pinned Lean 4.26.0 / exact restored Mathlib. Nine source-owned new modules, 52 named declarations, all owner kernel checked, no sorryAx, frozen for independent replay. Search758's separate BinaryPVRecursion1070 and truncation sources supply the actual recursion bridge; their checks/counts are separate from this inventory.

## Headline
BinaryPVNamedSentence.N_term_independent:
    ¬ExtendedProvable N_term ∧ ¬ExtendedProvable (.not N_term)

The exact closed named binary sentence says that there is no valid grammar whose actual ordinary CYK membership decision equals the power-of-two target decision on all valid marked words. It uses four concrete intrinsic binary PV formed symbol names: validBinary, markedCode, cykBinary, rawPowerCode. No supplied grammar table-decoding oracle, FP black box, arbitrary standard function, or unbounded time recursion remains. The standard structure considers every canonical binary grammar/word; the genuine polynomial binary-length cut has the actual retained literal finite grammar family G_depth(i) agreeing on all retained marked words. N_term_standard and N_term_cut prove the two truth values directly. ExtendedProvable is the explicit classical first-order binary PV₁ presentation (exact Jeřábek base and guarded notation code schemas, open PIND), strengthened by all term-bounded ordinary IND, hence includes inherited sharply bounded IND. This completes the explicit named binary counterpart to the previously verified relational Ntotal/Nfail/Ntree and sorted VPV named statements. No statement about arbitrary standard-equivalent formulations follows; no unrestricted SAT/P≠NP endpoint is asserted.

## Concrete intrinsic translation
BinaryPVCNCompiler.compileCode_rep/compileTerm_rep/compileMatrix_rep prove mutual structural compilation of every actual formed CN Code/CTerm/CMatrix into intrinsic binary Code/Term. Numeric sort represented by bitlength, strings by actual canonical bits. Every source constructor handled, including zero/one, addition/product length clocks, length, truncated predecessor, first string bit disagreement, formed comprehension/minimization, and bounded string recursion (actual truncation via companion BinaryPVRecursion1070.rec_rep). Formula evaluation returns genuine Boolean characteristic. Instantiations of the preexisting checked validCode and rawCYKCode give binary validBinary_exact and cykBinary_exact, for every binary input. Previously checked rawPowerCode exact Boolean predicate retained unchanged.

## Nine modules
- BinaryPVSortedRep (3): shared unary length/canonical binary representation, exact Base polynomial clock formation.
- BinaryPVSelect (3): actual formed conditional, bit equality and binary truncated predecessor.
- BinaryPVCompare (7): actual low-to-high comparison and equality, no primitive numerical test oracle.
- BinaryPVRawIteration (1): actual raw notation-predecessor recursion; exact stage invariant under explicit guard.
- BinaryPVSortedComprehension (5): exact CN comprehension using actual raw prefix as unary index.
- BinaryPVSortedMin (7): exact bounded minimum with formed earliest-success marker and length decoding.
- BinaryPVCNCompiler (12): full intrinsic mutual code/term/open-matrix structural compilation and exact standard semantics.
- BinaryPVNamedGrammar (3): exact genuine original raw parser/CYK/POW2 algorithm agreement of named binary terms.
- BinaryPVNamedSentence (11): exact literal closed named binary syntax, genuine standard truth, actual retained grammar and cut countermodel, two-sided proof independence including inherited induction.

See BINARY_PV_NAMED_AXIOMS_1070.txt and BINARY_PV_NAMED_SHA256SUMS_1070, exact owner audit. Published proof-calculus correspondence remains explicitly the chosen finite-context ordinary first-order natural-deduction source presentation, not an automated translator of arbitrary external proof notation.
