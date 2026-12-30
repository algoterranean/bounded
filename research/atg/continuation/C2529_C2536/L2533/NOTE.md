# L2533 — actual native SAT terminal semantics and internal finite witness rosters in PA

## Main advance

The literal historical formula `PA_TDec` (L2517) was interpreted in every genuine pure PA model in L2525. This cycle removes the remaining use of an assumed V0 model for its **actual semantic terminal property**. In every model satisfying the six literal Peano axioms and the literal full first-order induction schema:

`actual_named_PA_nonzero` proves that the historical formula holds iff there are an internal valid historical decision code a and a positive internal degree d such that **every nonzero arithmetic code z** has a truthful terminal computation of the original native machine, with the original clock and SAT verifier. This is an arbitrary-model equivalence, not standard equivalence or a replacement SAT statement. The proof establishes that the actual canonical original marked-string guard is equivalent to z≠0: quotient-history length and the actual mod-2 last bit are derived from PA division and β coding.

## Actual finite choice

`collectD f` is a literal pure arithmetic formula, for *arbitrary* literal formula f with witness and index slots. Under actual PA induction it proves that if ∀i<N ∃w f(w,i) then a single pair (a,b) exists whose internal β row at every i<N is a witness for f. The induction handles an internal nonstandard N and uses actual β append and predecessor; this is not external enumeration of standard indices. The result follows from PA alone. The generic auxiliary theorem exposes Base, BetaExtend, induction and predecessor; all are discharged by `actual_PA_collect`.

`actual_native_collect` uses the *full* old two-sorted syntax interpretation, with arbitrary parameter environments, to collect actual old formula witnesses into one internal β sequence. It does not assume existence of those witnesses beyond its explicit pointwise existence premise.

`actual_PA_SAT_assignment_roster`: in every literal PA model, for each internal bound N, a β-coded roster supplies a verifier-approved assignment for each internally satisfiable input i<N. The actual old `ordinaryRawVerifierFormula` includes the original raw verifier and its precise empty-word exception. This is an internal finite collection (including nonstandard bounds), not an algorithm and not a polynomial length or complexity bound.

## Relation to the independence attack

For a positive PA model of the literal historical `PA_TDec`, the named semantic equivalence gives a single valid actual code and internal degree over the entire carrier. We also expose the exact paid clock witness rather than inventing a proxy marker, and collect actual clock witnesses from this one code for internal finite input intervals. The same literal old `firstRecord` and `clockFormula` are used; only a formerly existential clock witness becomes a free parameter and is collected.

This provides actual PA semantic finite-witness infrastructure for any forthcoming positive model argument. It does **not** produce a positive model, show external efficient witness retrieval, remove any BRCP assumption, or prove PA independence. The PA model can have nonstandard code/d and β rosters of arbitrary internal sizes. The remaining arbitrary-model comparison to independent standard PR `Bad` machine definition and exact BinaryTDec is not established here. Nor is a full V0/TV0 axiom interpretation needed or established for this narrow endpoint.

## Verification

Lean 4.26.0 with exact recovered archive and pinned Mathlib; replay order NativePA2533, MarkerPA2533, FiniteChoice2533, NativeCollection2533, ClockRoster2533. Source, logs and manifest stored beside this note. No commit/push.
