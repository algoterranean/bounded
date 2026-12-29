# X2456 independent verification — actual Cook pipeline and exact I4/U3

The audited subject is the literal historical binary deterministic SAT sentence, not an annotation-relative or new surrogate statement.

## Exact theorem status
- I4: IO-US for the concrete historical family (IOUS V FP H), ordinary NP=coNP (ConventionalNPCoNP), and ordinary P≠NP (PneqNP) imply that neither BinaryTDec nor its negation is provable from T2PlusExtra.
- U3: IO-US and NP=coNP alone imply that the negation of BinaryTDec is unprovable from T2PlusExtra.
- T2PlusExtra is the exact checked binary-calculus presentation: actual base PV derivation axioms, every universal closure of a standard-true bounded formula (TrueBounded), and ordinary induction of every bounded formula (BoundedIND). Do not generalize to every arbitrary first-order encoding of P vs NP without translation theorems.
- The ordinary standard equivalence holds in both directions: D2442 exact_standard_iff establishes that standardStructure satisfies the identical BinaryTDec exactly when PeqNP. The independent replay passed, standard classical axioms only.
- The immediate independent recheck of A2454 ExactI4U32454.lean against the previously compiled dependency cache passed: physicalBuilderMarked_actual, exact_general_strict_compiler, U3, I4 all depend on propext, Classical.choice, Quot.sound and no sorryAx. This discharges the former compiler premise; the explicit complexity assumptions above remain. NP=coNP is a strong conjectural premise and must not be described as standard consensus or as following from P≠NP.

## Physical endpoint
The local rule table has fixed arity per physical verifier; the raw historical SAT query is actual formed code. The initialized configuration, bounded physical execution, concrete CNF parser, generated valuation, and projection of an arbitrary accepted assignment to the original bounded checker were all checked in the native model interfaces. The proof uses the concrete historical IO-US model with same-filter ambient SAT agreement, not an assumed target model.

## Replay method
isolated-replay.sh compiles exact source into an isolated fresh directory, placing that directory first and excluding original artifacts for this cycle's ROOT/G/A/L source modules. Earlier checked cycle/archive cache and Mathlib are reused. This is an independent replay of the current pipeline, not a claim that the entire historical archive and Mathlib were built anew. Source SHA-256 is captured at replay time. Each module is rejected on Lean failure, sorryAx, or a declaration using sorry. The separate immediate headline and exact standard equivalence logs are included.

## Verified outcome
All 16 current pipeline source modules independently rebuilt from scratch into the isolated directory; all recorded replay-time source hashes match. The subsequent ExactI4U32454 source independently compiled against those fresh modules, including both headline theorems. D2442 exact standard equivalence was independently replayed. The I3/U2 conditional native-solver wrapper also passed without sorryAx; its remaining BRCP-to-NativeSolverData input has not been discharged by this audit. The exact I4/U3 outcome is independent of that remaining interface.
The combined five-claim wrapper SevenFiveAccepted2455 also independently replayed: I1, I2, I4, U1, U3, only standard classical axioms.
