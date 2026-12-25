# Cycle1068 old-language scope check

Four modules independently owner checked in pinned Lean 4.26.0:
- Reduct: explicit old arithmetic signature reduct of arbitrary formed CN Interp, exact numeric terms, LE and bit.
- Formula: all bounded and full literal old syntax translates into CNFormula, with exact semantic equivalence and independently sorted binder shifts.
- Barrier: actual nativeNames validity/verification/terminal codes all have outer Code.mini and hence are not primitive old arithmetic signature symbols; literalTotal nativeNames and its negation fail oldFormula.
- Image: all old→CN translated formulas with old-term environments satisfy oldFormula. Therefore literalTotal nativeNames is not the direct translation of ANY literal old FullFormula with such environments.

This is only a syntactic identity limitation, not a theorem that no equivalent old-language formula exists. In particular the expanded literal VPV theorem must NOT be advertised as the same literal old-language TV0 theorem by inclusion. A legitimate next result needs (1) old-signature formula(s) that define the actual marked verifier and terminal/valid predicates in the relevant models (with actual supplied or represented computation certificates, and exact negative polarity), and (2) checked V0+literal MCVP model satisfaction for each reduct or an equivalent derivation translation. The current modules do not supply either finished condition. No conventional PV1 extension is claimed.

Owner logs /tmp/oldLanguageReduct1068c.log, /tmp/oldLanguageFormula1068c.log, /tmp/oldLanguageBarrier1068b.log, /tmp/oldLanguageImage1068d.log; all exit0 and only ordinary axioms. Six C1068 active modules overall (including TimedSimulator, TwoClockPhaseArgs) with 35 printed declarations.
b0f2461ce7205677716eb3df8214d2e012873a981cca65972b8f866bf483db51  research/atg/formalization/PaperIIActualOldLanguageReduct1068.lean
b993c5cc6b8fc03b40179cdd4cf2143d86a2604e7092f88ea4d7704f04c67f9d  research/atg/formalization/PaperIIActualOldLanguageFormula1068.lean
21ff565aafe2ad63e41ad8e7eaa186bd553f7154b083e12be30a5525c7a4284b  research/atg/formalization/PaperIIActualOldLanguageBarrier1068.lean
4891d1c65384d0e98dff24a453ec0ffa73ab8a2d13070cb377235c85299ef8e1  research/atg/formalization/PaperIIActualOldLanguageImage1068.lean
