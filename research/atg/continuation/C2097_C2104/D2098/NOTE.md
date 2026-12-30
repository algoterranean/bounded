# D2098 — Full actual original comparator and all-paid row descent

**The D2074/D2082 comparator gap is closed in the distinct printed-source primitive-L IND extension.** Not a new conventional independence theorem, and not a proof in the smaller historical Ax-only calculus.

The original comparator is the unchanged G2036 lessCode: binary notation recursion of the genuine lessScan, with actual paid clock S(a+b), starting at zero and updating previous flag if current bits are equal, else using the current right-argument bit. We prove exactly that it accepts iff primitive a<b, where strict order means a≤b ∧ a≠b. No semantic evaluator assumption.

## Actual object proof

1. **Complete paid scan invariant.** lexStep_branch combines D2090's digit order equivalence in both directions, actual bit0 and selector proof, and exact formula equality transport. lexStep_source discharges both MSP parity splits in the actual source logic. scan_half3 uses original guarded lessScan recursion for all nonzero clocks q and half ms q 1, including exclusion of a zero even parent when q≠0. scan_step_lex3 transports the exact length recurrence |q|=S(|ms q 1|) to the MSP tails and the physical scan flag. This yields genuine open object PIND (inv3_base, inv3_step, all_paid_lex) and arbitrary specialization paid_lex_at. For every paid prefix p, it proves the two implications between primitive strict a<b and the lex state
   msp(a,|p|)<msp(b,|p|) ∨ (msp(a,|p|)=msp(b,|p|) ∧ lessScan(p,a,b)=1).
2. **Saturation, no semantic assumption.** D2090's actual digit equality/tail injectivity proves tail_eq_source for even different shift indices. Primitive-L open ordinary IND then proves shiftM_source: msp(msp(a,1),i)=msp(a,S i). Actual open PIND proves self-saturation msp(a,|a|)=0, using this shift identity and the original length recurrence. From D2090's strict digit order margin, actual primitive order reflection across the next tail (tail_le_source) and ordinary IND prove monotonicity monoM_source at every shift. Combining with zero boundary gives saturation_dominance: if a≤q then msp(a,|q|)=0. A separate primitive-L open ordinary IND proves both operands below a+b (addBounds_source); hence the original q=S(a+b) saturates both arguments exactly.
3. **Original comparator, no changed clock.** lessCode_expand applies the original term-composition axiom at q=S(a+b). At this clock both high MSP tails are zero. In the invariant only the Boolean lower flag can then establish strict order. lessCorrect_source proves both directions of lessT(a,b)=1 ↔ a≤b∧a≠b in actual object natural deduction.
4. **Both former hypotheses resolved.** D2090's primitive strict successor boundary and the exact type of lessCorrect_source now prove lessSucc_source : Derives [] lessSucc. Together with D2082's actual lessZero_source, these discharge both prior conditional comparator hypotheses in D2074's actual proofScan/goalScan index descent.
   - proof_all_paid_closed_source : Derives [] (.all (embedOpen (invOpen proofScan pIdx1 pIdx2)))
   - goal_all_paid_closed_source : Derives [] (.all (embedOpen (invOpen goalScan gIdx1 gIdx2))).
   These are proofs of the original formed checker all-paid-index formulas, not merely truth of corresponding finite evaluations.

## Scope and next work

Same exact distinct source extension as D2082/D2090; only primitive-L **open** successor IND plus historical open PIND and base/term/notation axioms. The source's sharply bounded ordinary IND includes every primitive-L open induction instance; earlier actual PaperIIBinaryPrintedAxioms1072 already includes these source axioms and BinaryPVInheritedInduction.lean already proves them in initial retained cuts. Primary: Jeřábek, [The strength of sharply bounded induction](https://users.math.cas.cz/~jerabek/papers/t02.pdf), Definitions 2.1–2.2. This does not establish ordinary IND in noninitial hulls. No original historical Ax mutation or claim of independent proof in historical Ax alone.

Next native obligation moves **beyond comparator and row descent**: use the now-unconditional paid local-factor facts in the source extension to prove the original explicit resolution receipts imply acceptance/assignment transport within the actual object theory. This requires index-addressed rows, clause/assignment semantics expressed in actual formed Code, proper bounded source proof of all parsed terms and witness maps, and final Q transport for the real E/U/R normalizer. The source calculus proof must still be integrated with the archived printed-proof interface. None of those gaps is solved by finite evaluator checks or the new comparator proof.

Controls separately check the actual lessScan paid invariant, dominance saturation, original lessCode, and original successor boundary. They are not used as object premises.

Replay: 32 named D2098 Lean checks and 13,344 finite cases (9,216 paid invariant, 2,080 saturation, 1,024 original comparator, 1,024 original successor boundary).
