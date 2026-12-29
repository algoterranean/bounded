# G2460: actual finite BRCP success-region native compiler — complete

The actual guarded success-region compiler is now fully checked. No archived edits, no project commit or push.

Final theorem:
- ActualCoverage.actual_manuscript_coverage: given the original guarded BRCP on ordinary unary P regions, produces an actual nonprincipal ultrafilter and for every fixed guarded roster descriptor i a fixed producer descriptor j whose valid pack is U-large. No extra computational compiler or closure premise remains.
- ActualCoverage.actualFixedPairCompiler and actualDataCompiler supply the concrete native compiler needed by the manuscript coverage argument.

Proof layers:
1. RegionCoverage (5 audited): native BRep tests imply ordinary inP by the actual native-to-ordinary compiler. Physical finite conjunction compiles every finite guarded success intersection; manuscript unary-P BRCP yields restricted guarded BRCP, then real nonprincipal ultrafilter.
2. FixedPair (4): execute actual fixed clocked roster/producer native descriptors on unary input; serialize full seed and raw outputs into one exact data verifier input.
3. DataKernels (6): composition with the fixed original native receipt checker r, on the exact marked historical triple.
4. RowsSemantic (3): roster equality makes duplicate parse checks redundant; negative-empty equivalence.
5. PackSemanticCore (3): exact actual row decode, recursive row-list decode and pack syntax characterization. PackSemantic (5): instantiate A2462's actual dynamic row checker; physical normalized default rows and receipt agree for all malformed/valid words.
6. RowChecks (7): actual native positive witness checker (not semantic UNSAT), clamped raw-row extraction, length bound, negative-bit selection.
7. DataFieldsCore (5) and DataFields (8): A2462's actual native selectMap and rowsAll, full raw and negative-roster filtering, complete guarded row-check, negative-empty and receipt fields on literal framed inputs.
8. GuardedData (6): residual correctness is needed only when the native row checker succeeds. This guarantees every negative row is a legal raw formula, so the actual L2461 residual renderer applies without forcing behavior on malformed input. The native checker uses exact receipt r and raw residual formula.
9. ActualCoverage (3): compile actual residual_native_legal from L2461, compose with native negative roster, instantiate GuardedData, DataCompiler, FixedPairCompiler, and the final manuscript coverage theorem.

All 55 printed axiom audits clean (standard Lean axioms only, with axiom-free cases). A2462 parser/row kernels, D2458 packed indexed lookup/count, and L2461 residual renderer are actual checked imported modules. The hypothesis is guarded BRCP on ordinary unary P regions, not unguarded BRCP; this latter version had been shown inconsistent for malformed roster inputs. We have not proved BRCP itself, nor the outstanding complete dynamic controller and NativeSolverData realization. This resolves the specific feasibility/coverage compiler gap, not the entire independence theorem under BRCP alone.
