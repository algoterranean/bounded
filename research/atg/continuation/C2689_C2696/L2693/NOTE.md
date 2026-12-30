# L2693 — exact PR candidate checker and literal arithmetic graph compiler

## First headline: actual candidate proof checker is unconditionally PR

L2677 external candidate PAProof soundness and natural-code checker soundness/completeness relative to PAProof were already verified, and L2685 discharged all hard syntax operations, including exact under-binder substitution, induction/quantifier schemas and malformed decoding. This cycle implements the remaining local 18-rule dispatcher.

* LocalBody2693 defines exact schema bodies over native formula/term codes and previous raw line indices. All 18 bodies are primitive recursive via native verified decoder, constructor/schema PR, faithful implication decomposition, optional operand lifting, and fixed Peano axiom lookup.
* Dispatcher2693 constructs an 18-element fixed roster with exact arity checks and numeric tag lookup, defaults to none for every invalid tag. rule_exact_lt checks all supported tags and every list arity, malformed operands and wrong/missing prior lines; checkLine_outside handles all unrecognized natural tags. dispatch_exact proves equality to the actual original L2677 checkLine for every input, no oracle. Thus checkLine_PR, codeStep_PR and numericProof_PR are unconditional actual standard primitive-recursivity theorems. They complete standard PR arithmetization prerequisite, and do not change the proof code.

## Second headline: actual literal Sigma1 graph construction for arbitrary PR

PRGraphBase2693 builds pure literal arithmetic standard graphs for zero, successor, actual Mathlib square-pairing/unpairing, composition, and pairing. The pairing relation is explicitly branched arithmetic (a<b and y=b²+a, or a≥b and y=a²+a+b). Graphs have the previous literal Sigma certificate, exact reduction to one existential witness + bounded matrix in every genuine PA model. Standard exactness is stated in all standard environments; no accidental zero-tail assumption.

PRGraphRec2693 constructs primitive-recursion graphs with actual beta finite histories. The formula inspects a base value, bounded sequence of exact step outputs g(pair(z,pair(i,u))), and final value. For every standard natural length its beta history exists by actual prior beta singleton/append; exactness by induction on sequence positions. The formula is literal sigma1 using existing sigma_beta, sigma_dall and sigma_ex closure proofs. The theorem actual_PR_graph for arbitrary Mathlib Nat.Primrec is kernel checked; hence exact standard graph representability is no longer an unproved external theorem in this branch. This is semantic/arithmetic representability on the standard model, not yet all-model uniqueness/totality for arbitrary inputs.

ActualProofFormula2693 applies this theorem to the actual natural checker, after Boolean-to-0/1 and Mathlib pairing. Formula existence/choice is noncomputable because Nat.Primrec is a Prop in Lean; no explicitly printed enormous Gödel number for the chosen formula is claimed. ProofD and RejectD are positive literal Sigma1 graph predicates for acceptance/rejection; standard exactness applied to the actual candidate. Positive certificates for acceptance/rejection at standard numerals transfer to every genuine PA model by prior Sigma1 upward absoluteness. RejectD is a separate positive graph formula, not yet proved equivalent in all models to negation of ProofD. Such exclusivity requires internal total/functionality of the full graph, not merely standard exactness and upward transfer.

## Boundaries and next steps

This does not identify the candidate's external proof calculus with a textbook full PA Hilbert or sequent calculus. Although it has full induction, equality substitution and quantifier rules, notably its contra is an inference rule on theorems rather than standard Hilbert contraposition axiom under assumptions. Do not infer propositional completeness or HBL automatically. Need an explicit equivalence/embedding of a named complete first-order PA calculus (or add exact classical schema and prove the extended checker PR) and its proof checker transfer. Need arbitrary genuine PA model graph totality/functionality and internal syntax transformations, then literal Prov/Con and HBL derivability (or a standard justified syntax transport). No Gödel II claim for current candidate.

No conventional P versus NP independence from PA reached. In particular the sought ¬D→Con(PA) remains absent. These checked ingredients make the separator proposal meaningful but do not make it true. No external push.

## Reproduction

Warm verified L2669→L2677→L2685 and Narrow2645/StandardDense2645/NumeralAbs2653, pinned Lean 4.26 Mathlib cache + historical source/object archive. From bounded-repro run replay.sh with module names in dependency order: LocalBody2693 Dispatcher2693 PRGraphBase2693 PRGraphRec2693 ActualProofFormula2693 (only successful modules included in verified cache). Final count and status below.

Final seal: **26 clean endpoint audits across four checked modules**: LocalBody (6), Dispatcher (7), PRGraphBase (7), PRGraphRec (6). All ordinary Lean axioms only; no sorryAx. ActualProofFormula2693 checker-specific formula, numeral transfer and consistency sentence source remains pending recheck at seal and is NOT counted. The verified generic actual_PR_graph theorem and unconditional numericProof_PR are independently complete and can be combined at the meta level; do not count the pending specialized source as a verified endpoint. No push.
