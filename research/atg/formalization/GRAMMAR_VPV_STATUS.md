# Cycle1038 — actual sorted VPV universal schema model and N_term

Seven new modules, pinned Lean 4.26.0/official Mathlib v4.26.0. All
compiled successfully individually; the final ordered replay and all
66 axiom audits are in GRAMMAR_VPV_AXIOMS.txt (standard Lean
foundations only, no custom axioms or sorryAx). 

## Genuine many-sorted structures and actual named sentence

GrammarVPVSorted (6 theorems): actual distinct Nat and canonical finite
string carriers, genuinely separate typed ultrapower quotient per
sort, polynomial-measure cut for each sort. Every actual bounded
typed operation acts pointwise on the same quotient, with proved
representative-independence and cut closure. Exact typed operation
terms, open formulas, evaluation, quantified universal transfer via
actual ultrafilter Łoś on open matrices. No ill-typed values or tag
guards. The earlier tagged model is unnecessary in this conclusion.

GrammarVPVNamed (7): interpreted concrete grammar decoder/valid,
marked-word test, executable CYK membership and power2Raw, with
number outputs 0/1. Actual standard sorted model has no agreement
grammar; actual cut contains the same G_J sequence as the manuscript
and all marked cut words lie below its coordinate horizon. Both
truth profiles proved at exact typed quantifier semantics.

GrammarVPVLanguage (11): actual typed unrestricted first-order
formula syntax with finite-type dependent environments; genuine
universal quantifier and existential defined by classical duality.
Literal closed sorted N_term, with a string grammar quantified first
and a string word quantified second, exact number-term equality and
valid/marked guards. Standard and actual cut realization equivalence
proved, as well as general two-model independence for any standard
true set of universal typed matrices.

## Cook–Nguyen definition family, not a generic opaque operator axiom

Primary source: Stephen Cook and Phuong Nguyen, *Logical Foundations
of Proof Complexity* (2010), prepublication draft pp. 113–114
§5.6, equations (5.37)–(5.41); p.176 §8.1, Definition 8.1, 8.2
and (8.1),(8.2); p.127 Theorem 6.16, Cobham characterization.
https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=186
https://www.cs.toronto.edu/~sacook/homepage/book/

GrammarVPVSchemes (18): actual canonical trim/ofFn comprehender
(5.37), actual least-index below bound or bound (5.38), actual
predecessor (5.39), least distinguishing bit selector fSE (5.40)
and extensionality consequence (5.41). Base bounds are constructed
from zero, one, number variables, string lengths, addition and
multiplication. All operations have checked polynomial unary value/
string-length bounds. Limited recursion is actual Nat recursion:
F(0,x)=G(x), F(y+1,x)=trim(take(t(y,x),H(y,x,F(y,x)))).
Equations (8.1),(8.2) and bound proved, including base case.

GrammarVPVBase (6): literal typed open matrices for every fixed
nonlogical base axiom in CN Definition 8.2: B1–B11, B12′, B12″,
L1, L2, (5.40), and SE′ (5.41). Actual arithmetic, length and bit
functions; order and bit atoms are Boolean-characteristic terms = 1.
All 17 matrices proved true in standard canonical model and actual
cut. Padding universal contexts by unused variables is harmless.

GrammarVPVAxiomSchemas (11): literal open matrices for all (5.37)
and (5.38) instances taking an arbitrary prior typed formula and
actual base bound term, with typed syntactic substitution theorem
for minimizer arguments. Exact (8.1),(8.2) matrices for typed formed
base G, step H and base length bound; the dependent context ordering
is explicit. Proves all four standard and cut families without any
axiom assumption. Numeric bound symbols are extensional abbreviations
of their original base bound syntax, not arbitrary added input
functions; their realization is Base.op.

GrammarVPVTheory (7): actual inductive universal axiom family
VPVExpanded collecting fixed base and all four defining schemes;
axiom_standard, axiom_cut, expanded_models_std, expanded_models_cut.
expanded_independent is exact closed N_term truth in standard and
falsity in actual cut, which **both satisfy all literal schema
instances**. capply_extensional proves different bound witnesses or
different formation names with the same actual standard run agree
in the cut. A nonproof corollary explicitly requires a sound calculus.

## Exact scope of VPV specialization

CN Definition 8.1 constructs L_FP from the old language and pd,fSE,
then actual comprehension/minimization operators from prior open
formulas and old bounds, and actual limited recursion from prior G,H
and old bounds. These are precisely the constructor families modeled
above. By structural induction over any finite formation code, map
each syntax symbol to its actual standard operation (the checked
constructions provide its polynomial bound); interpret each symbol in
the quotient by capply. Source number and string variables map to the
same distinct carriers. Order/bit map to characteristic-number terms;
the standard and cut interpretations agree by the open matrix Łoś
theorem. Each source nonlogical axiom instance is one of the checked
literal matrices (up to fresh unused universal variables, argument
order, or explicit base-term abbreviation). Thus the usual CN VPV
reduct of each structure satisfies the defining axiom family.

The chosen executable membership and P2 decisions of Cycle1037
are ordinary FP. CN Theorem 6.16 and Definition 8.1 supply their
formation name(s); if represented by alternative equivalent standard
operations, capply_extensional shows the same interpretation in the
cut. Consequently the ordinary model-theoretic VPV specialization
of the paper's selected named sentence is justified by this
external primary-source correspondence and ordinary first-order
soundness. It is significantly stronger than the former tagged
generic universal bridge.

Precisely what is not kernel-checked: a parser/enumerator for CN's
entire external finite construction-code syntax, a concrete Cobham
formation derivation for the actual CYK routine, the full external
CN LK2 proof syntax/calculus, or the theorem identifying all FP
algorithms with CN formation codes. We rely on the cited published
formation theorem at that final interface. The expanded typed
schema model, every defining equation family, and literal closed
sentence contrast are kernel-checked. This is not a claim of
single-sorted binary PV1, which requires its own bit-length cut and
literal binary formation/induction axiom mapping. Nor is it a proof
of all possible grammar encodings or P≠NP.

## Reproduce

After Cycle1037 GrammarNamedBridge, in the same pinned environment:
    for m in GrammarVPVSorted GrammarVPVNamed GrammarVPVSchemes GrammarVPVLanguage GrammarVPVBase GrammarVPVAxiomSchemas GrammarVPVTheory; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean"
    done

c4299465cadd81cfef0ab71dbef1e6083fb5798be47154d35324ea37a8fc433b  research/atg/formalization/GrammarVPVSorted.lean
e97676f9678a60a6a612e06cb536b1b15d7e0b441c191dcb436f973c7aca4ab2  research/atg/formalization/GrammarVPVNamed.lean
5b831a9feb87ce5b166b5062725b55cbb0ca5b5c4dff02f95559b1ecbda3de78  research/atg/formalization/GrammarVPVSchemes.lean
0af374691e07d04b03699a8fcd9f9bb97235cc5cd7bc188cd7f08992ebdf5fcf  research/atg/formalization/GrammarVPVLanguage.lean
bdd004872809a7cc015673f0a3c78044b90bd73db9430401fe4b60d48b60d4b8  research/atg/formalization/GrammarVPVBase.lean
68d8ae9ded42447c72c9aea116f2f0f72e3b54a9c585466321194b676df6cfc1  research/atg/formalization/GrammarVPVAxiomSchemas.lean
c1fc8d2de741b297911df68aee026c1bc7047e74e3e7a6e113f950135dae5358  research/atg/formalization/GrammarVPVTheory.lean
