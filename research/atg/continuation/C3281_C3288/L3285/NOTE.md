# L3285 — literal PA proof-sensitive transport for actual bounded execution

L3277 established the exact original conventional PA_TDec equivalence to
the signed output of a literal functional graph (unique internal numeric
output, physically faithful to actual arbitrary code and degree).
This cycle avoids the previously attempted expensive separate existential
correctness wrapper: fixed output pins directly substitute the required
numeral into the prior verified runGraph3277 and satScanD.

FixedOutput3285 verifies both actual literal pins, with original runGraph
output 2/1 and original SAT check output 1/0. Its signedCorrect3285 is the
actual literal arithmetic disjunction of correct YES and correct NO.
ClosedRun3285 quantifies e,d≥1, every nonzero internal input; this is
the ORIGINAL input domain. Validity is forced by even one successful
terminal at the nonzero numeral 1 (the prior actual
numeric_terminal_implies_valid). The all-model equivalence to PA_TDec
requires no assumption about truth of P=NP or code correctness. Explicit
capture-avoiding closure by substitution of zero yields FBound2805 0,
a genuinely syntactically closed arithmetic sentence.

FaultKinds3285 separates the exact literal failure predicate into
output 0 (timeout/default), false-positive YES verdict and false-negative
NO verdict. This is equivalent to the negation of signedCorrect; for a
valid native code and nonzero input the timeout is exactly an actual
complete physical all-live execution at the given internally quantified
polynomial bound. Invalid code/zero input default is not called a
physical computation. No extra condition on the formulas' legal SAT
grammar is inserted into the original universal input quantifier.

This is semantic-to-syntactic representation transport for the exact
conventional question, not a proof of any separation or independence.

FaultDelta3285 verifies actual existential-bounded-matrix Sigma
representatives for BOTH signedCorrect3285 and faultD3285 on arbitrary
internal e,d,F. Because the actual fault disjunction is exactly the
complement of signed correctness, correct and incorrect outcomes are
independently represented by explicit bounded arithmetic witness
matrices. These can support a proof-theoretic analysis of real failure
witnesses, rather than only a metatheoretic negation.

ProofTransport3285 obtains actual literal Hilbert implication proofs in
both directions and both polarities via HilbertComplete2805 (the standard
classical first-order completeness theorem for this exact Hilbert
presentation, EXPLICITLY an interface premise, not kernel-proven here).
It applies actual HilbertPA.mp to transfer derivability and
nonderivability. normalizedTransport3285 additionally transfers the
actual normalized literal internal provability predicates in ALL PA
models, via previously verified normHBL1_fixed and normHBL2_fixed;
this includes nonstandard represented proof codes, not merely standard
metalevel truth. The equivalence of independence claims is transport
only: neither side is shown independent. Soundness of the actual
Hilbert calculus is already checked; only the completeness application
is external.

FailureSentence3285 constructs the actual syntactically closed
counterexample statement: for every internal code e and degree d≥1,
some nonzero F satisfies literal faultD3285. It is equivalent in every
literal PA model to the negation of the original PA_TDec. This is a
quantifier-exact translation, including invalid codes (whose numeric
graph defaults to timeout). In the valid-code subdomain each witness
falls into one actual physical fault kind. The earlier restricted
fixed-degree lower-bound or annotated solver statements are not used.

FaultProofTransport3285 (checked) similarly obtains Hilbert implications
and actual MP proof equivalence between the literal closed failure
sentence and negated PA_TDec, using precisely HilbertComplete2805.
It transfers the normalized internal proof predicate for the negation
by HBL1/HBL2. Thus a proof-sensitive route can now use the two
actual closed sentences (universal correct signed outcome versus
universal disjunction of concrete failure kinds) without changing the
ordinary P/NP question, subject to the standard completeness interface.
This removes the earlier literal row/clock/representation concern, but
does not make any further independence premise true.

## Reproduction

Pinned Lean 4.26.0, checked prior role archives, original historical
archive and Mathlib as in replay.sh. Execute:

    bash replay.sh FixedOutput3285 ClosedRun3285 FaultKinds3285 FaultDelta3285 ProofTransport3285 FailureSentence3285 FaultProofTransport3285

Seven modules, 27 principal axiom outputs (2 axiom-free), no sorryAx or
compile errors, standard classical Lean axioms only on other outputs.
No claim of a kernel-proof of completeness or of P vs NP independence.
