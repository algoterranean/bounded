# Cycle1037 — actual executable named decisions and universal expansion

Five new source modules all compiled cleanly in pinned Lean 4.26.0
and official Mathlib v4.26.0. GRAMMAR_NAMED_AXIOMS.txt contains all
47 theorem audit lines (7+16+8+10+6), standard foundations only or
axiom-free; no custom axioms or sorryAx. The old Cycle1036 explicitly
unverified .draft is superseded by the checked GrammarCYKAlgorithm.lean.

## Genuine executable decisions

GrammarCYKAlgorithm.lean (7): ordinary executable finite Boolean
CYK stage tables, each computed from previous stage, addressed lookup
by finite list scan, actual terminal/binary rules and split range.
stage_correct proves exact genuine Derive for positive spans of length
at most the stage. cykMember_correct proves the actual decoder and
complete executable decision agree with actual ordinary recognition,
including empty epsilon and malformed input handling. power2Raw is
an executable marked-word check using Nat.log2 and finite zero-bit scan;
power2Raw_correct and decisions_agree prove exact literal P2Raw semantics.

GrammarCYKCost.lean (16): actual instrumented scanAny, scanGet,
lookupRun, splitRun, ruleRun, cellRun, mapRun and stageRun with checked
result equivalence and explicit visit/scalar-operation bounds.
stageRun_cost proves a polynomial scalar/list operation bound
k*stageBudget+1, and stage_length bounds actual table entries.
GrammarNamedBridge.decoded_size and actual_decoded_stage_bound
specialize q and rule count to actual grammar bit length. The parser
and power2 test are actual executable finite structural routines;
their ordinary polynomial resource analysis is separate from the
instrumented CYK inner-loop count, not an exact Turing step or Lean
runtime certificate. Input n for named decisions is actual raw data
length, so these are genuine ordinary FP algorithms, not arbitrary
oracles or unbounded derivation search.

## Actual universal function expansion and N_term

GrammarNamedModel.lean (8): tagged standard universe combining unary
numbers and canonical strings. Lang has all genuine polynomial-measure
bounded operations as function symbols (output-bound property, not a
claim that all such operations themselves are FP). Standard structure
uses their actual functions. Mathlib actual ultrapower, full elementary
diagonal, actual measure on quotient, polynomial cut closed under
every such operation by verified finite sums and fixed powers.
Actual Lang.Substructure Cut satisfies UT, the set of **all standard
true universal sentences in this expanded language**, by genuine
Mathlib IsUniversal substructure transfer. Named unary valid/marked,
binary cykMember and unary power2Raw function symbols are interpreted
by the actual executable functions and Boolean output values.

GrammarNamedSentence.lean (10): literal closed Mathlib first-order
sentence N_term = not exists valid grammar G, forall marked raw F,
cykMember(G,F) = power2Raw(F). Explicit bound-variable/quantifier
realization theorem. Standard pumping gives N_term true. Actual cut
retains one actual G_J at nonstandard depth; every represented marked
F has polynomial length below its horizon, and both real named decision
terms agree by actual coordinate evaluation. N_term_semantic_independent
proves neither N_term nor its negation semantically entailed by UT.
No missing positive/negative computation histories or oracle action.

GrammarNamedBridge.lean (6): decoded input-size and polynomial CYK
bound specialization. Any standard-true universal theory in Lang
is contained in UT; both models demonstrate its N_term semantic
independence. universal_named_nonproof gives nonproof for any
explicitly sound calculus on that language.

## Scope and remaining interpretation obligation

This is the actual universal-function expansion model and closed named
term result, not merely a semantic oracle or a base-language predicate.
It uses a tagged **unary-number/canonical-string** standard universe.
It establishes the universal-function argument for any actual VPV
interpretation into this language whose translated axioms are universal
and true of the standard functions. The complete literal VPV symbol/
axiom translation and verification of those hypotheses is not supplied
in this module; the generic soundness corollary does not silently stand
in for a verified VPV calculus. Single-sorted binary-length PV/PV1
requires a distinct binary length cut and exact translation; not
claimed. Earlier three closed N_total/N_fail/N_tree independence
theorems in actual V0 and V0+MCVP TV0 remain verified and unconditional.

## Reproduce

After prior GrammarClosedTree chain, use same pinned PATH and official
Mathlib checkout. Additional official cache target (same tag v4.26.0):
    lake exe cache get Mathlib/ModelTheory/Complexity.lean

With LEAN_PATH=BUILD, run:
    for m in GrammarCYKAlgorithm GrammarCYKCost GrammarNamedModel GrammarNamedSentence GrammarNamedBridge; do
      lake env lean --root="FORMALIZATION" -o "BUILD/$m.olean" "FORMALIZATION/$m.lean"
    done

0e3fa596cbb18e92b0cf08bb2f231f147f4fa8cc3e70bfe5982a9635826265fd  research/atg/formalization/GrammarCYKAlgorithm.lean
587fe4b672f4463b7fd2e5555d97d3c9778d0809cdf52d814a125afcf0941701  research/atg/formalization/GrammarCYKCost.lean
f9419549e2e145d7b768ddc5a94ea9a72b77bf34afed40b21e03170ea14a7096  research/atg/formalization/GrammarNamedModel.lean
8f584afa67b65d0c226bbcc24331a5c66a7874ea510038a4f30ca7d6380a1f20  research/atg/formalization/GrammarNamedSentence.lean
33318cac8b61bbd6141a900b82c74c6f22df99c40ee00ddc395df4ebcccaa3b5  research/atg/formalization/GrammarNamedBridge.lean
