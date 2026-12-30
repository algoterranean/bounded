# A2438 — ordinary deterministic polynomial TM to binary formed verifier

## Status: full one-direction compiler checked

All five modules passed on Lean 4.26.0 against the actual archived syntax and machine semantics. The final theorem is:

    ATG.C2438.tuple_complete {n} (P : Args n → Prop)
        (H : ATG.C2430.TupleNP P) : ATG.C2430.FormedNP P

This proves the TupleVerifierCompiler.complete direction of A2430, without a compiler existence premise. Its printed axiom dependency is exactly [propext, Classical.choice, Quot.sound], not sorryAx. All statements use the actual self-delimiting verifier definition PNP.Complexity.inNP_verifier_sd and the actual binary formed Code, Term, and OpenFormula definitions. Arbitrary fixed deterministic polynomial-time TMs, not merely one verifier, are handled.

### Construction

1. **MachineStep2438.lean**: finite transition table dispatch using the formed equality/select functions, four-symbol base-4 tape stacks and exact move/write semantics. stepTerm_exact, packedStep_exact implement a literal single ordinary PNP TM step, including frozen terminal states.
2. **MachineRun2438.lean**: packs state and both stacks with a fixed bit-capacity, uses actual bounded notation recursion with a cap controlling only the requested prefix, proves linear tape-side growth and an exact polynomial bit-capacity. runCode_exact, stack_fits_capacity, finalState_exact implement genuine ordinary machine execution.
3. **MarkedWord2438.lean**: positive high-marker numeric encodings are converted by formed recursion to ordinary base-4 tape stacks; initTerms_exact gives the literal initial machine configuration.
4. **PairEncoding2438.lean**: formed bit duplication, exact low-bit extraction and concatenation, compilation of the actual encodeSD self-delimiting input/certificate encoding, formed fixed-arity tuple encoding, and wordMark_of_pos covering every positive natural number.
5. **OrdinaryCompiler2438.lean**: formed polynomial length clocks, exact allocated certificate and machine input bounds, final state checking, sound and complete positive numeric witness correspondence with the original ordinary verifier, and tuple_complete.

### Replay

Use existing A2430 objects (NativeVerifier2430.olean, StandardBridge2430.olean) and shared archive/mathlib object paths from check.sh, then:

    ./check.sh -o MachineStep2438.olean MachineStep2438.lean
    ./check.sh -o MachineRun2438.olean MachineRun2438.lean
    ./check.sh -o MarkedWord2438.olean MarkedWord2438.lean
    ./check.sh -o PairEncoding2438.olean PairEncoding2438.lean
    ./check.sh OrdinaryCompiler2438.lean

The corresponding successful logs are step.log, run-new.log, marked-direct.log, pair.log, and ordinary-new.log.

The reverse compiler (formed predicates to an ordinary polynomial-time verifier) is D2434's separate task. The native strict Cook agreement/model bridge and ultimate I4/U3 integration must separately be checked before reporting those final independence results as fully formalized. No archive edits, commits or pushes.

## Direct ordinary P compiler (root-requested extension)

Sixth module OrdinaryDecision2438.lean also passed. It constructs an actual formed Boolean decision code directly, without introducing a nondeterministic certificate:

    ATG.C2438.tuple_P_formed {n} (P : Args n → Prop)
        (H : PNP.Complexity.inP (ATG.C2430.tupleLang P)) :
        ∃ c : Code n, ∀ x : Args n, evalCode c x ≤ 1 ∧
          (evalCode c x = 1 ↔ P x)

The more general decisionCode_exact applies to arbitrary marked formed input. Its supporting markedFinal_exact and the endpoint tuple_P_formed both were kernel checked with standard axioms only. Replay OrdinaryCompiler2438.lean with -o OrdinaryCompiler2438.olean, then run ./check.sh OrdinaryDecision2438.lean. Logs ordinary-build.log and decision.log.
