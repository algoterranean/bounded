# D2466 — Actual variable-descriptor paid search interpreter

## Result

The formerly missing native search interpreter is now checked in Lean.
The two fixed physical programs needed by the historical schedule are
provided without an abstract runtime/compiler assumption.

- `NativeShadowRead2466.lean`: extracts exact bits from the physical
  third tape of a bounded decision wire row. It uses the literal third
  head field 4 and third work-cells field 9 (decision has five tapes),
  the real parameter-preserving native table builder, trit slicing,
  and exact decoded bit extraction. Every output bit, including trailing
  false bits, is preserved. The paid head determines output length.
- `NativeShadowExec2466.lean`: translates each legal search code using
  Z2467's actual serializer, invokes the actual archived
  DynamicConfigIndexFull.actualRowAt_native at the full unary time bound,
  and compares actual physical terminal rank to the true machine q.
  `paid_search_native` proves exact output or [] for nonacceptance on
  every raw F, legal arbitrary C, and explicit unary time T.
- `PaidSearchNative2466.lean`: adds the checked actual native parser
  guard on arbitrary code words, including malformed-code default [].
  It proves the literal historical `searchValue` at its actual clock.
  The final routine adapter is exactly

  ```lean
  theorem actual_routine_search_paid :
      ∃ f : Word → Word, WRep f ∧ ∀ (r : Routine) (F : Word),
        f (encode [encodeRoutine r, F, U ((F.length+2)^r.degree)])
          = searchValue r (mark F)
  ```

The clock is physically supplied in unary; no assertion of polynomial
runtime in the bit length of an unbounded binary degree is made.
The module includes separate `actual_paid_search_native` and
`actual_clocked_search_paid` results. All of these use the
original historic search semantics. They do not assume source-output
correctness or choose outputs.

## Verification

Lean 4.26.0 checks passed; final logs read-pass.log, exec5.log and
paid-pass.log record the central axiom audits. Each uses only
propext, Classical.choice, Quot.sound. No sorryAx, custom axioms, or
admitted theorem premises are introduced. The source and exact API
were handed to root and G for the dynamic scheduled solver assembly.
No push, and no modifications to archived source.
