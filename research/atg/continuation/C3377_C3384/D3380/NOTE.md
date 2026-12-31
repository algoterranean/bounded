# D3380 — global internal state shape, actual case disjunction and z-independence

Imports the genuine D3364 literal core row formula, D3372 decoded local row uniqueness/action legality and actual PA arithmetic, not an alternate core machine.

## Verified global decoding and literal guards

- CaseDecode3380 (7): actual oldCases3364/outerCases3364 list membership iff exact finite side/phase/slot/scan hypotheses; actual literalCoreRow3364 evaluation iff one of those original literal cases evaluates true. Old row case guard exact semantics: state ordinal equality with actual affine state term, internal source-state/row parameter guard, exact physical scan symbols, and actual source rank-backed destination requirement precisely for active finish26. The actual body formula is unchanged.
- TagUnique3380 (5): every original core tag's exact list prefix decomposition, global tag/local offset uniqueness by D3372 actual model block disjointness, reverse actual old-block encoded local range, unique internal p and finite slot from actual local radix expression (including p=0 for zero-radix blocks).
- DecodedShape3380 (5): explicit sum type of actual decoded shapes: old finite side/phase/slot/internal p, arrival finite move/internal destination p, cleanup finite phase/side/sign, rewind finite sign. **shapeExists3380** gives a valid actual shape for every arbitrary internal ordinal below the complete core count, and **shapeUnique3380** gives equality of the whole decoded shape (not only a block number) for any two shapes of the same internal state. Exact old affine offsets and sizes and shape local bounds are proved; all in genuine arbitrary ModelsPA.
- NoZ3380 (7): changing only existential source-destination z (variable12) leaves actual literal output terms and source guards invariant where applicable; exact actual **oldNoZ3380** for every old body outside active finish26, including invalid-side finish, plus arrival and cleanup. Good-side finish retains the original destination guard and source destination decoder uniqueness. This is the necessary z-noninterference bridge in the existentially closed core relation, not a new canonical destination assumption.
- OuterSem3380 (7): actual literal arrival/cleanup case guard semantics; exact literal affine state addresses for arrival, cleanup and query rewind; actual arrival parameter population equals q+2 inside PA.

- ShapeCase3380 (6): exact opened-environment permutation for literal existential closure and a generic formula closure theorem avoiding eager expansion of the giant core disjunction. All four actual shape-to-literal-case iff bridges checked: old case corresponds to valid shape address/parameter, active finish actual source-destination guard, body; arrival/cleanup/qrew likewise exact. The physical scan values are actual fixed finite trits in the external environment, not independently chosen.

## Remaining global output and range

The actual global internal state decoding, literal disjunction membership/guards and nonfinish z-independence are now independently verified. The final theorem still must compose these into the single visible coreRowD3372/3364 relation with existential p,z, invoking D3372 local output uniqueness and action legality for the selected unique case. In particular finish z must come from sourceDestGuard and be unique by actualCodeDecode3229; nonactive finish and other bodies can select z=0 because NoZ3380 proves independence. Every destination emitted by each actual phase must be proved in its core block or terminal range (D3372 generic block bound only). A3377 proves wrapper and packing from a suitably global literal core legal-total theorem; that premise has **not** been discharged. No physical arbitrary-internal run/clock or PA original D equivalence/independence theorem.

Replay from repository root:
```sh
bash research/atg/continuation/C3377_C3384/D3380/replay.sh TagUnique3380 CaseDecode3380 DecodedShape3380 NoZ3380 OuterSem3380 ShapeCase3380
```
Pinned Lean 4.26.0; exact earlier PA modules and historical archive.

Optional global selection assembly source was not kernel checked by checkpoint: direct specialization overflowed the elaborator on the giant generated formula; generic membership-parameter abstraction was interrupted before completion. It is separated from the verified role, not counted. Next loop can reconstruct using literalMembers3380, openedLiteral3380 and the four shape guard iff lemmas, with generic formula parameterization to avoid reduction of the giant syntax.
