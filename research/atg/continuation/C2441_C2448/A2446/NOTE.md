# A2446 — Actual NP=coNP closure and native T2 source model

## Completed and kernel checked

Nine modules, 57 named theorem declarations (including two independently replayed historical strict Cook lemmas and the former draft's native transfer). All actual syntax and ordinary machine modules use the archived Lean 4.26.0 objects. No sorryAx or additional axioms.

1. WordFromQueries2446: actual native binary-notation scan reconstructs a positive high-marker word from literal presence and bit predicates. ordinary_queries_formed_word consumes two ordinary deterministic polynomial-time tuple predicates and a formed bit clock bounding the result, and outputs the exact actual formed Code. Trailing zero payload bits are preserved.
2. OrdinaryOutput2446: exposes each final ordinary TM configuration field from the already-checked A2438 paid polynomial simulation, and implements exact stack digit extraction. right_output_formed removes the need for separate ordinary P query machines when the ordinary machine's exact output convention is the right-of-head tape list at the paid clock. This is a genuine fixed-machine-to-formed-word construction, not a proof that a specified Cook machine meets the output convention.
3. NativeBounded2446: the historical A2422 draft is fully replayed using the exact native archive source definitions via the slim alias. full_bounded_coord proves bounded elementarity of the actual non-full represented source quotient under strict open-existential coordinate agreement and fixed bounded verifier closure. Endpoint bounded induction, literal ordinary induction, and every true universal bounded matrix transfer are all checked.
4. NativeT2Assembly2446: actual sourceBinary model, actual base PV axioms and all inherited bounded IND and true universal bounded axioms. The old-language conventional terminal sentence is transferred by D2434's exact theorem. ConventionalT2Assembly2446 discharges the standard negative half using D2442's conventional P≠NP theorem for the very same binary sentence.
5. IOUSStrictCook2446: independently replayed exact L2421 historical source coordinate query-and-decoder semantic proof. StrictT2Assembly2446 integrates this into the actual source model.
6. ActualNPcoNP2446: combines A2438's ordinary→formed compiler, D2442's formed→ordinary compiler, and ROOT2447's conventional NP equivalence. **conventional_verifier_closure : ConventionalNPCoNP → BoundedVerifierClosure** has no additional compiler premise. All fixed bounded matrix truth verifiers and their formed witness projection follow from the actual ordinary NP=coNP hypothesis. The same module provides native source model and literal I4/U3 assembly with ordinary P≠NP negative direction; remaining strict agreement and terminal premises describe the actual source rather than arbitrary target-model assumptions.
7. ActualStrictT2Assembly2446: exact ordinary NP=coNP source assembly after reducing strict agreement to the concrete ambient agreement and general represented strict Cook query compiler. U3_ordinary_compiled_source and I4_ordinary_compiled_source are checked. These are not yet the manuscript's unconditional-with-respect-to-implementation acceptance theorems.

All printed audit outputs in the nine successful logs are standard Lean axioms [propext, Classical.choice, Quot.sound] or subsets. The final native assembly still requires actual IO-US ambient agreement, native strict Cook source construction, and actual old-language terminal truth on that very same source. IOUST2Assembly2446.lean.draft is intentionally not counted as checked; its historical model/terminal imports were still building. No archive edits, commits or pushes.

## Important interface

    ATG.PaperII.NativeT2Assembly2446.conventional_verifier_closure :
      ATG.C2430.ConventionalNPCoNP →
      ATG.PaperII.FullBoundedTransfer2446.BoundedVerifierClosure

This compiler closure is closed modulo exactly the conventional complexity premise, not a formed-complement or TM implementation hypothesis.

## Replay

Run ./check.sh -o module.olean module.lean in dependency order WordFromQueries2446, OrdinaryOutput2446, NativeBounded2446, NativeT2Assembly2446, ConventionalT2Assembly2446, IOUSStrictCook2446, StrictT2Assembly2446, ActualNPcoNP2446, ActualStrictT2Assembly2446. Existing source dependency object paths are configured in check.sh. All nine modules have passing logs. No draft source is included in the verified theorem count.
