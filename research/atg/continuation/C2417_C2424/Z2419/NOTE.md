# Z2419: BRCP positive-model construction components

This cycle formalizes the checked raw-CNF/advice and neighborhood components of the C2415 BRCP model plan for I3/U2. No archived source changed; no commit or push. These are not a complete native PV₁ model or a complete proof of I3/U2.

## Kernel-checked against historical PaperII

- `BatchAdvice.lean`: actual `RawParser.verify` (not an abstract SAT predicate), executable bounded numeric advice menu with membership and polynomial cardinality, exhaustive conflict finder over the advice triples, eventual all-fiber safety conditional on `GlobalSafety` and `SearchClosure`, and the represented safety theorem in the actual historical `Large Nat` interface. The `smallIndex_rep` theorem gives all sequences of bounded polynomial magnitude using actual projection and clipping.
- `BatchResidual.lean`: exact raw residual OR by actual historical `Selector.family` with identity on a singleton and explicit contradiction on empty/malformed rows. Actual witness lift/project, existential equivalence, and polynomial raw length bound.
- `BatchCoverage.lean`: literal roster match, raw parse checks, actual positive witnesses and one residual negative receipt. A negative row's hypothetical represented satisfying witness transports into the residual; checker safety then excludes it. `mask_correct` proves the actual row status equals existential represented SAT, under explicit pack projection/lift closure. It never appeals to ambient negative SAT truth.
- `BatchChain.lean`: classical choice recursively selects one actual successful pack generator per fixed roster on nested infinite feasible neighborhoods. Every member of every selected all-fiber roster is covered modulo U; proof of whole-fiber coverage is axiom-free. `batch_ultrafilter` uses the archived genuine Mathlib ultrafilter constructor (see adjacent log for its separate replay status).
 
- `BatchController.lean`: concrete executable checker exact equivalence, guarded all-fiber roster enumeration, actual first-valid-literal-match scan and termination if any selected pair is present in the finite prefix. These establish abstract data-program behavior, not a native TM compiler bound.

## Open native interfaces (must not be conflated with completed model)

1. Native FP enumeration closure: executable exhaustive finite bounded-advice search has the polynomial count theorem, but a checked physical compiler/runtime bound placing its outputs in the historical unary witness enumeration remains `SearchClosure`. The native full ESNL safe checker construction and event discovery are external to these results (`GlobalSafety`).
2. Roster generation: every represented recipe's entire polynomial numeric-advice image must occur in a legitimate well-formed roster. `RosterCoverage` specifies this. Actual per-coordinate recipe evaluation enumeration and exact native parser/pack construction need physical implementation.
3. Actual all-fiber pack generator is the BRCP premise; `SuccessClosure` must be verified by fixed polynomial-time code on these concrete data. `PackClosure` explicitly requires fixed recipes for row witness extraction, residual and receipt extraction, and lifting represented witnesses. Neither mask correctness nor model existence is assumed by these interfaces.
4. Build the single annotated-free native decision controller from these packs, with a polynomial time bound using an internal degree and actual native history checker; verify arbitrary represented machine applications including self-generated formulas, exact bounded quantifiers, and full binary PV operations/PIND. No arbitrary native controller or model realization is claimed here.
5. Transfer to standard total-decision D, and combine with the negative direction and the target theory's model soundness. The new files alone do not close I3 or U2.

## Build

Fresh Lean 4.26.0; compile archived `PaperII.lean` unchanged to a local olean directory, then compile the files in order BatchAdvice, BatchResidual, BatchCoverage, BatchChain, BatchUltrafilter, BatchController. Last module additionally imports archived PaperIIPCMModel and its unchanged Mathlib dependency. Each file prints axioms for designated results. No new sorry/axiom declarations.
