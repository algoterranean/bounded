# Z2451 — physical fair BRCP controller, historical naming

This cycle works on the positive-model construction for I3/U2 using the actual historical native machine and clock semantics. It does not close I3/U2.

## Verified

- PhysicalLoop: normalized/legal guarded stage semantics, exact lazy fair-prefix stopping, concrete tape-state encoding and native ordinary repeat/sequence linker with its exact first terminal Boolean verdict. The raw query is marked at stage lookup.
- PhysicalCost: the stage overhead contract yields a fixed exterior polynomial for every fixed covered prefix. The accumulated paid bounds use only the actual descriptor clocks of that finite prefix.
- PhysicalNative: reverse-compile the one linked ordinary program and physically specialize it to unary seed m while retaining the raw query. Actual historical terminal history and packed native clock follow from its ordinary terminal execution. Legal and malformed branches use one common internal unary degree; malformed input can be handled at a fixed exterior polynomial threshold if its separate early-parser contract holds.
- PhysicalBRCP, PhysicalCoverage: use the repaired legal generator from R2449, D2450's exact native roster descriptor and guarded BRCP ultrafilter. Every represented legal query obtains a fixed covered stage on a U-large set; the physical native history and corresponding actual static/clock/firstRecord packet follow under the stage-body contract.
- UniformSeedRows2451: closed, actual uniform WRep construction for the marked code of any fixed legal source native program specialized to unary seed. It computes every physical transition row using historical native arithmetic (variable div/mod), finite original table lookup, exact translated destination and all eleven action fields, table flattening and marking. This supersedes the earlier PrefixEmit draft.
- PhysicalNames: compose that native code producer with historical rank producer; independently reuse the historical physical bounded-history and variable-degree clock producers for exact WRep trace/clock names on legal code and unary bounds.

There are 34 explicit `#print axioms` checks across the seven modules. Lean 4.26.0 compilation passes. No sorryAx, and none of the seven sources declares any axiom or contains a sorry/admit. The logged dependencies are standard Lean axioms where applicable.

## Open interfaces

1. Actual construction of a fixed ordinary stage body implementing BodyContract (runtime generation of arbitrary clocked descriptors, actual variable-budget simulation, pack parsing and search selection, state tape rewrite) and MalformedContract (early rejecting grammar parse before slow stages). The linker, reverse compiler, seed specialization, cost and terminal history theorems are checked *conditional* on these precise implementation contracts.
2. Transfer of the actual historical WRep code/rank/trace/clock producers to the closed represented advice family (or its formed-code equivalent); coordinate pointwise native terminal history alone does not prove representation of a selected sequence of histories.
3. Same-solver assembly of the full literal D and use of R2449's actual safety result with represented PackClosure; independence is not inferred merely from the finite-stage calculations.
4. BRCP must use the normalized legal raw generator. R2449 found the unguarded universal BRCP inconsistent; the present positive-model route explicitly uses the repaired premise.

No claim of full formalization of I3/U2 or any unconditional P-vs-NP independence theorem. No network publication.
