# Cycle1042: literal CN VPV and printed LK2 nonproof

Five additional pinned Lean 4.26.0 modules, 38 audited theorem
declarations. All five final replay exit codes 0, no warnings/errors
or sorryAx; see GRAMMAR_VPV_TEXTBOOK_AXIOMS.txt for every audit.
The strongest result is

    ATG.GrammarVPVTextbookTheory.textbook_VPV_independent :
      ¬GrammarVPVTextbookLK2.Provable LiteralVPV textbookNterm ∧
      ¬GrammarVPVTextbookLK2.Provable LiteralVPV (.neg textbookNterm)

This is a genuine syntactic two-sided nonproof theorem for the
selected Paper I N_term, not a complexity separation. The literal
source sentence uses actual intrinsic formed codes for all four raw
grammar, marked input, CYK membership and power-of-two predicates
supplied and checked in Cycle1041. It has the primitive CN surface
negation, existential, conjunction, universal, disjunction,
and equality. It is proved false in the actual polynomial cut
of a nonprincipal standard ultrapower and true in the actual
standard two-sorted structure. Both are models of the entire
literal source universal VPV defining axiom family.

## Modules and exact scope

* GrammarVPVTextbookSyntax (18): actual primitive two-sorted formula
  syntax with typed finite de Bruijn variable contexts, capture-avoiding
  substitution and weakening; proof of semantics of each connective
  and congruence for the two primitive non-equality relations.
  fromMatrix lowers previous source implication to negation/disjunction;
  source conjunction and implication abbreviations are expanded.
  textbookNterm and textbookNterm_semantics give the actual source
  sentence and its equivalence to the checked formed-source sentence.
* GrammarVPVTextbookLK2 (5): primitive two-sided sequent rules from
  CN PK/LK/LK2, separate left/right weakening, exchange and contraction,
  negation/conjunction/disjunction, cut, universal/existential both
  sorts with substitution/eigenvariable context, equality E1--E5
  for both sorts and actual non-equality primitive predicates,
  and literal universal theory axiom substitutions. All derivation
  rules are sound by actual induction. textbook_independent proves
  two-sided nonproof for every standard-true literal source universal
  axiom theory. No soundness postulate or proof translation hypothesis.
* GrammarVPVLiteralAxioms (9): actual literal defining matrices
  (5.37),(5.38),(8.1),(8.2), with literal formed source terms for all
  old bounds and minimizer substitution, genuine formed cutoff
  truncCode (comprehension of first t bits), and exact standard
  truth of all four schemes for arbitrary prior intrinsic formed codes.
* GrammarVPVLiteralBase (1): literal source matrices for all 17
  fixed axioms B1--B11, B12-prime, B12-double-prime, L1, L2,
  (5.40), SE-prime (5.41); all standard true.
* GrammarVPVTextbookTheory (5): actual inductive literal VPV axiom
  family, theory-level standard truth and standard/cut satisfaction;
  final two-sided syntactic nonproof of the actual primitive
  closed source N_term and its negation.

Primary source: Cook and Nguyen, Logical Foundations of Proof
Complexity, prepublication text §1.1 PK, §2.3 LK, §4.4
Definition 4.25--4.26 LK2 (Theorem 4.27), §5.6 equations
(5.37)--(5.41) and §8.1 Definitions 8.1--8.2 and equations
(8.1),(8.2).
https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf
https://www.cs.toronto.edu/~sacook/homepage/book/

The prior Cycle1041 limitation (surface connectives and printed
LK2 rule families not yet represented) is discharged at the level
of typed abstract syntax and exact rule schemas. This is not a
byte-level parser of the PDF, a theorem about arbitrary external
proof-file encodings, or a proof of alpha-equivalence for an
external named-variable parser. The variable convention is an
intrinsic typed encoding of the free/bound/eigenvariable conditions.
Binary one-sorted PV1, the main parity TD and dual, and the
original SAT-search endpoint are separate; none is closed here.

## Reproduce

After Cycle1041 GrammarVPVUniversalSourceLK, in the pinned Mathlib
project with LEAN_PATH including the dependency build:

    for m in GrammarVPVTextbookSyntax GrammarVPVTextbookLK2 GrammarVPVLiteralAxioms GrammarVPVLiteralBase GrammarVPVTextbookTheory; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean" || exit
    done

Source SHA256:
93d135d004864b0054a9254ed02cc5e9031d5f5c7cf907c38297133afb50a352  GrammarVPVTextbookSyntax.lean
51922942790e0bd0d67376fb671e1f23920dadaed343e8ac438bb109f927a368  GrammarVPVTextbookLK2.lean
ccdb1de23ae5b0e0762630a7cbe163adbebb25aeb46d9e1ac8828b6ef2cf17fe  GrammarVPVLiteralAxioms.lean
96931ef2771517f3af0ca36ea523997cf0452a5fc9211f798f237c9369cf8eb7  GrammarVPVLiteralBase.lean
7f392db74b2e3bc68d46da15e83e91a15a01e29bc02a939394f2fce5388d2958  GrammarVPVTextbookTheory.lean
