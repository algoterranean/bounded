# L2709 — corrected proof kernel ↔ natural checker ↔ explicit Hilbert PA; HBL scope

## Exact corrected checker and syntax correspondence

L2701 added separately named tag18 for the ordinary classical Hilbert C formula, and established standard PR and all-model total representability for the new natural checker. L2709 now completes its actual mixed-rule semantics and proof correspondence, not an assumed extension.

* PlusKernel2709: corrected PAProofPlus proof datatype, every older rule and tag18; all-model semantic soundness for every genuine PA model/environment. Old candidate proof embedding checked.
* PlusChecker2709 and PlusComplete2709: exact mixed old/new checkLinePlus sound and complete w.r.t. PAProofPlus, full list proof soundness and postorder serialization. Both directions. All actual malformed raw code/tag/arity cases handled.
* PlusNumericExact2709: exact accepted natural checkProofPlus code iff PAProofPlus, standard numeric scan agrees with actual proof list, numericProofPlus sound in every genuine PA model.
* HilbertCore2709: explicit classical Hilbert PA calculus in the native arithmetic syntax, with K,S,C formula axioms, modus ponens, quantifier theorem generalization + instantiation/distribution/shift, equality reflexivity/substitution, existential duality, actual six Peano axioms and full formula induction. Formal proof-equivalence (both directions) with PAProofPlus. Redundant old rules ident, double negation elimination/introduction, theorem contraposition and existential introduction derived from K,S,C with a checked local propositional deduction theorem; no propositional completeness oracle.
* FreeSide2709: genuine classical quantifier shift side condition, exact de Bruijn drop/lift identity for every formula where index0 does not occur free. Hence ordinary side-condition shift is derived from literal all_shift.

This is an exact syntactic correspondence to the explicitly named classical Hilbert presentation, not merely semantic equivalence of formulas. Mathematical identification with conventional first-order PA uses the standard classical Hilbert completeness theorem and syntactic naming/de Bruijn translation; a fully Lean mechanized textbook FOL completeness theorem and named-variable syntax transport remain separate. Do not overstate this.

## Actual literal provability / consistency

PlusProofFormula2709 uses actual corrected numerical checker and the stronger total-functional PR graph theorem (L2701) to choose a literal pure-arithmetic graph. The resulting PlusAccept / PlusReject are positive Sigma1, all-model logical complements, both exactly correct at standard numerals in every genuine PA model. ProvPlus is the literal existential closure over the proof code, with Sigma certificate. ProvPlus_standard iff explicit HilbertPA has the proof. ConPlus is the literal consistency assertion for this particular corrected checker representation, true in the standard model by all-model semantic soundness.

semantic_H1: for every actual external HilbertPA derivation of a sentence, its literal provability-as-numeral statement holds in every genuine PA model. This resembles HBL1 semantically. With textbook completeness and syntax correspondence one can derive external theorem-to-theorem HBL1, but this cycle does not claim a machine-checked standard textbook completeness theorem or internal proof-code witness transformer for HBL3.

## Exact standard code transformations, and why HBL2 is still open here

ProofTransforms2709: successful old/new rule lookup unchanged on older-line tail extension; exact prefix extension for full accepted scans. Actual standard proof-list concatenation + one literal modus-ponens instruction (indices q.length and 0) gives genuine PR mergeCodes. Proved correctness for ALL ordinary numerical proof codes p,q accepting antecedent and implication, with the exact original numerical checker. GenTransform2709 similarly appends the actual theorem-generalization instruction, standard PR and correct. NumeralProofTransforms2709 lifts these two correct transformations to their literal accept predicates at standard proof numerals in every genuine PA model.

This is **not** the internal HBL2 assertion for arbitrary nonstandard witnesses of ProvPlus. The all-model total graph theorem guarantees functionality but does not automatically transport an external equality between PR programs to arbitrary PA models: graph selection and Lean Nat.Primrec extensional equalities are not necessarily PA-internal syntactic identities. To get HBL2, need the actual internal proof sequence encoding/decoder and concatenation identities on arbitrary PA-carrier proof codes, proof-checker local rules and accepted histories preserved internally. HBL3 additionally needs internal proof construction for a literal computation/acceptance witness and representation of syntactic substitution/diagonalization. Until these are checked, do not invoke Gödel II for ConPlus. No proof of sought ¬D→Con(PA), hence no new conventional P vs NP independence.

## Reproduction

Pinned Lean 4.26 Mathlib + historical archive, verified L2677/L2685/L2693/L2701. Run replay.sh from bounded-repro in module order PlusKernel2709 PlusChecker2709 PlusComplete2709 PlusNumericExact2709 HilbertCore2709 PlusProofFormula2709 ProofTransforms2709 GenTransform2709 NumeralProofTransforms2709 FreeSide2709. Optional FreeSideExact2709 late file only if verified. All verified module logs/receipt hashes separate from earlier attempts. No push.

Core verified seal: **41 endpoint audits across 10 modules**, all ordinary Lean axioms only, no sorryAx. FreeSideExact2709 optional late replay excluded at core seal; if later verified separate cache and receipt. No independence or fully internal HBL2/3 claim.
