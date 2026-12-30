# L2557 — actual formed binary PV semantics and literal named BinaryTDec bridge in arbitrary PA

## Main theorem (verified)

`actual_binary_named_PA` proves for every arbitrary type-zero arithmetic carrier A with literal Peano axioms and full literal first-order induction P, and every arithmetic environment ρ:

    feval A ρ PA_TDec ↔
      BinaryPVFOL.Holds (actualBinary A P) Fin.elim0
        ATG.PaperII.BinarySharpSAT1071.BinaryTDec

This invokes the original `BinaryPVLiteralGrammar.compile_exact` and **actual constructed Bridge**, not the standard model theorem. In this binary structure every intrinsic, actually available `BinaryPVFormation.Code` is interpreted by the true total and unique pure arithmetic graph produced by its formation. It is not a default or arbitrary assignment to the other function symbols.

## Construction

1. `LiteralCore2557.LiteralFn` is a literal PA graph with exact value for every environment, using output slot zero followed by the finite tuple of argument slots. Zero, successor, add and multiply graphs immediate.
2. `BaseGraphs2557.lenFn` uses actual length graph from L2525. `mspFn` uses L2549 exact arbitrary internal halving graph; `smashFn` uses actual unique exponent graph 2^(len x·len y). No extension axioms.
3. `LiteralCalls2557.call_eval` gives capture-safe function-call graph substitution; `strong_literal_induction` derives strong induction for any literal formula from ordinary literal PA induction by induction over all earlier values.
4. `Composition2557.composeFn` binds one argument at a time, using fixed finite syntax, and proves the exact graph for arbitrary formed composition.
5. `NotationRow2557.rowD_eval` gives exact row semantics for actual notation recursion: when index k=0 use g; otherwise take actual half(k), retrieve earlier row, use parity-selected h0/h1, and apply zero completion if result exceeds actual b bound. This matches the original `BinaryPVFormation.recValue` definition.
6. `NotationHistory2557.history_exists` constructs a complete β-coded prefix for every internal k (potentially nonstandard) by literal PA induction. Extension invokes half(k)<k, preserves all old rows through actual β append, and uses the exact row equation. `history_unique` uses literal strong induction to compare outputs at every index with the earlier half-index in the common prefix.
7. `NotationFn2557.notationFn` has actual total/unique literal graph and `recRun_zero/step` prove the true formation equations. This is not a well-founded meta-level recursion over a potentially externally ill-founded model: the full internal finite history and its uniqueness are proved in PA semantics.
8. `ActualBinary2557.formedCode/formedTerm` mutual recursion over actual intrinsic Code/Term constructors, each yielding a certified LiteralFn. Thus all native function symbols, not merely the ones used in the target formula, obtain exact mathematical semantics.
9. The actual Bridge uses number projection = canonical numeric bit length, string and magnitude identities; length surjectivity follows from L2549 literal PA marked comprehension and the zero-length case. The actual formed lsbCode has value remainder mod2, using its true notation step branches; the actual bitCode therefore has precisely the old canonical numeric string bit relation. The remaining bridge fields follow by exact formed primitive equations. `actualBridge` checked against the original archived interface.

## Significance and boundaries

This closes the arbitrary-model encoding-equivalence gap between the exact old historical SAT sentence (arithmetized in PA) and the actual named existing one-sorted BinaryTDec sentence in the canonically constructed PA binary structure. Combined with L2549, its historical clock and independently expressed arithmetic exponent formulations are also equivalent.

It is **not** itself an independence theorem in PA; neither a positive PA model nor a new credible independence premise is established. It certifies semantic interpretation and literal target equivalence, not a syntactic derivation in a particular PA object calculus. A separate task remains to show every actual BinaryPVProof.Ax and inherited induction scheme true in this PA-expanded binary structure, if needed to transport arbitrary binary-theory derivations. An independently implemented external ordinary TM Bad formulation, rather than the original native firstRecord/SAT checker, also remains separate.

## Verification

All prior L2517/L2525/L2533/L2541/L2549 modules freshly rebuilt (36 modules, source and exact archive). New replay order LiteralCore2557, LiteralCalls2557, Composition2557, NotationRow2557, NotationHistory2557, NotationFn2557, BaseGraphs2557, ActualBinary2557 (BaseGraphs independent of notation chain). Lean 4.26.0 and exact pinned Mathlib. All final new printed axiom results ordinary foundational axioms only. Source/log/checksum receipts retained. No public push.
