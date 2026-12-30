# D2090 — Exact primitive order and binary carry for the formed comparator

The target is the remaining actual original G2036 lessCode successor-boundary derivation, not conventional independence yet. D2082 closed lessZero in the distinct printed-source IND extension. D2090 builds the arithmetic subderivations needed for the actual lessSucc proof.

## Actual object proof results

All proofs below use the same distinct D2082 calculus, retaining the original historical Ax and adding only primitive-L OPEN ordinary successor induction. This is a syntactic subfragment of Jeřábek's [Definitions 2.1–2.2](https://users.math.cas.cz/~jerabek/papers/t02.pdf) and the project's already-existing `PaperIIBinaryPrintedAxioms1072.PrintedAx.ordinary`. It is not the smaller historical Ax-only calculus. No arbitrary true arithmetic axiom is assumed, nor semantic evaluator inference.

* Order monotonicity in the right successor argument: induct on the left; if the predecessor equals the right successor, its assumed order contradicts the original successor-order axiom. Reflexivity follows, then totality, successor injection, and exact successor-shift order equivalence. All are explicit natural deduction proof trees.
* Arbitrary primitive order splits at a successor, including the strict boundary `a < S b ⇒ a < b ∨ a=b`. Zero reflection and antisymmetry follow independently. `orderTrans_source` supplies the exact previously unresolved D2050 generic transitivity object formula, hence also `historical_mulClosure_source` for the original Boolean product guard. Neither is asserted in historical Ax alone.
* Ordinary IND on the **right** argument proves doubling monotonicity. Strict order yields the two-step margin `S(S(2a))≤2b`; equality of doubles forces equality of inputs.
* The actual original bit0Code sends every double (including zero) to 0 and every odd double-plus-one to 1. Even/odd equality thus entails object falsity. Combining this with exact doubling and successor cancellation proves each binary carry branch. The source base msp split provides both actual decompositions. `all_msp_carry_source` proves the primitive-L open universal-index carry relation `msp(Sa,i)=msp(a,i) ∨ msp(Sa,i)=S(msp(a,i))` by genuine ordinary IND.
* For `digit(e,a)=2a+e` and `lex(a,b,r)=(a<b)∨(a=b∧r=1)`, all four transitions are proved in both directions:
  `lex(digit(e,a),digit(f,b),r) ↔ lex(a,b, if e=f then r else f)`.
  This is the exact low-digit update used by G2036.lessStep, proved in object syntax rather than merely standard evaluation. The differing high-tail order case uses the two-step strict margin; equal tails use the previously proved successor relation; reverse strict order is excluded by antisymmetry.

* Actual Code-level connection: `lessStep_formula` derives the exact original term-composition equation; `bit_digit_source` identifies each actual bit from an msp decomposition; `eqBit_ground_source`, congruence, and `lessStep_digit_result` derive the original lessStep output exactly when both digits and the prior genuine Boolean flag are supplied. `lex_transport` is actual formula-level equality transport for all three terms.

## Remaining steps (not claimed)

To complete exact formed lessSucc, first combine the actual source msp parity split for both arguments at paid index len(p) with the now-verified local bit selector equations and lex transport to instantiate the lex transition with lessStep. Then prove the invariant by actual open PIND along the original lessScan paid clock: primitive strict order of a,b equals the lex state of their high tails at len(p) and lower-bit scan flag. At p=0 use len(0)=0, msp(a,0)=a, lessScan zero. The actual even/odd scan recurrences are already verified in D2082. Last, supply the high-tail saturation lemma for the original legal comparison clock S(a+b), with actual ordered msp and length arithmetic. Only then can one instantiate both original lessCode comparisons and use the now-proved primitive strict boundary. D2082's entire paid-index descent is still conditional on actual lessSucc, and no native independence claim follows yet.

Controls are independent finite standard arithmetic and actual lessStep evaluations, not used as object proof premises.

Replay includes 41 D2090 printed proof checks and 5,632 finite cases (1,024 primitive strict, 512 msp carry, 2,048 lex state, 2,048 actual lessStep).
