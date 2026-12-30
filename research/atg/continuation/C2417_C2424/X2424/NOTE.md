# X2424 independent verification audit

## Scope and result

Independent Lean 4.26.0 replay succeeded on seven role modules: L2421/IOUSAmbient, A2422/BoundedElementarity2422, G2420/PIND and Collection, and Z2419/BatchAdvice, BatchResidual and BatchCoverage. All were recompiled to a fresh local olean destination. For Z2419 the actual archived PaperII.olean was reused from the separately rebuilt role dependency; the role modules themselves were not reused. The seven logs contain 35 individually printed axiom checks; four declarations are axiom-free, the rest use only standard Lean axioms. No sorryAx, placeholder declarations or new custom axiom found in those files. This is significant supporting verification, **not completion of the seven mathematical independence/nonproof results**.

Full native dependencies still building, last observed 198/1774 successful modules; no completion of the archive replay, and no new end-to-end native I1/I2/I3/I4 or U1/U2/U3 certification can be inferred from standalone helper output. R2417 is independently audited by ROOT2423 rather than by its author.

## Native source / hypothesis findings

| Role | Exact intended advance | Required conditions that cannot be suppressed |
|---|---|---|
| D2418 | Actual formed binary BinaryTDec, actual finite Derives calculus, sharp induction and true universal-open augmentation; PCM/IOUS positive model, standard P≠NP separate opposite-polarity nonproof, then I2/U1. | Source integration not yet independently replayed against full native dependencies. AliasLanguage explicitly requires each symbol's formed Code and standard realization. AliasProvable concerns translated intrinsic formulas, not a separately mechanized external all-FP proof calculus; do not claim all semantic FP symbols without demonstrating their intrinsic realizations (e.g. representation/completeness theorem). |
| Z2419 | Actual raw parser/Val, finite polynomial-sized advice menu, residual SAT witness lift/project, exact selected-pack truth inside the represented hull. | GlobalSafety, SearchClosure (native unary enumeration contains the actual conflict-finder), valid selected roster and PackClosure. Recipe table evaluation is not automatically a native polytime program. No proof of the required finite-list pack existence or compiler closure for every list; no assembled model of S2 with concrete SAT solver yet. |
| G2420 | Strict PIND via first bad edge of a prefix, exact finite radix append/digit lemmas, sharp bounded collection using PIND and permitted pack operations. | Abstract coordinate Hull with small-index, prefix-representation and other closure; Solver.total ties fixed terminal evidence to represented Val, plus verdict uniqueness; Strict witness lift/project and represented query maps must exist for each matrix. Collection further requires PackOps and PackCheck compilation, not arbitrary unbounded exponentiation. Actual literal sigma1 formation, native compiler and model-axiom satisfaction are not certified here. |
| L2421 | Checked ambient-unsatisfiability argument via IOUS mask and eventual incompatibility; conditional exact same-filter witness transfer. IOUSNative and IOUSStrictCook are native integration candidates. | Native LCC and actual controller construction have not been independently replayed. StrictCook requires a represented actual raw SAT formula, standard completeness, and a represented witness decoder for each tuple/matrix, not yet available end-to-end. Therefore ambient agreement and strict formula agreement cannot be presumed from kernel-checked generic lemma alone. |
| A2422 | Checked full bounded elementarity kernel; native BForm syntax/model coordinate and ordinary induction transfer candidate. | StrictAgreement and BoundedVerifierClosure are explicit. The latter is a formed native packed NP verifier/projection for each bounded existential; PH collapse is an external reason to expect standard NP verifiers, not currently a fully checked compiler or code-formation theorem proving this interface. Ordinary induction/true bounded transfer thus does not establish I4/U3 without these bridges. |
| ROOT2423 | Actual archived first-order grammar and Derives, true open/bounded extras, SigmaPIND/SharpIND/BoundedIND, standard model proofs, semantic nonproof. | Object-language proof systems scoped to these explicit formations. Actual soundness/nonproof requires satisfaction of all extra axioms and the corresponding positive/negative sentence by actual models. Defining these theories does not establish their required nonstandard positive models or equivalence to every textbook presentation of S2/T2. |

All of the above role proofs express genuinely specified mathematical interfaces; the checked helper proofs do not assume the final independence claim itself. The substantive unresolved work is to construct/compile native model and witness interfaces rather than re-state the target as a new predicate.

## Replay invocation

The seven independent tests used the pinned Lean binary, fresh olean output, and the actual rebuilt PaperII archive object for Z2419, with the following module ordering:

```sh
for role in L2421/IOUSAmbient A2422/BoundedElementarity2422 G2420/PIND G2420/Collection Z2419/BatchAdvice Z2419/BatchResidual Z2419/BatchCoverage
do
  LEAN_PATH=/tmp/x2424-olean:/tmp/z2419-olean:/tmp/r2417-olean \
    lean -o /tmp/x2424-olean/"${role##*/}".olean "$role.lean"
done
```

No commit or push.

## Second independent replay after role updates

Subsequently recompiled A2422/PackedCertificate2422, G2420/Sharp and Normalize, Z2419/BatchChain, BatchUltrafilter and BatchController, and ROOT2423/LegalRoster2423. The last two Z modules additionally resolved historical PaperIIPCMModel and pinned Mathlib from the local environment. All seven additional replays passed; the entire audit now has **14 module passes and 64 printed theorem axiom checks, six axiom-free**, with all others restricted to standard Lean axioms. No sorryAx or errors in final independent logs. Native shared archive last observed at 332/1774 passes.

Additional scope:
- G2420/Sharp executes sharply bounded coordinate checks and prefix/bisection induction on the explicit Hull. Normalize handles positive combinations and sharply bounded universals; its all_correct still requires an explicit positive majorizing bound, compiler test equivalence, ArithOps and PackOps. These do not yet instantiate every actual literal sigma matrix.
- Z2419/BatchChain uses actual nested infinite neighborhoods under BRCP and SuccessClosure. BatchUltrafilter proves the actual archived Mathlib extending ultrafilter conclusion for those neighborhoods. The controller verifies concrete literal pack/roster matching; no native compiler with clocked run bounds from arbitrary valid recipes was proved. ROOT2423/LegalRoster eliminates the abstract coverage premise for parse-valid represented recipes in that concrete list algorithm, not the actual native machine closure.
- A2422/PackedCertificate2422 proves axiom-free packed verifier witness normalization; this does not fill the formed-code compilation gap.
- D2418's slim positive-model and sharp transfer files remove separate standard-equivalence dependencies, but remain subject to full native elaboration and actual alias realization scope. No end-to-end theorem is credited merely because these modules are now present.

## Third local replay

D2418/PaperIIAliasNumerical2418 was independently replayed using actual archived BinaryPVOpenInduction rebuilt by D2418. Both term/formula standard translation axiom checks passed. G2420/Sigma likewise independently passed its full positive Sigma grammar normalization and PIND lemmas. Its Sigma.compiled explicitly requires positive majorizing bounds and Strict-packed-test maps for every sharp universal; full_PIND additionally requires a represented Strict compiler for the final normalized predicate. This is substantial conditional proof-schema coverage but not the missing actual native arbitrary-formula compiler. The independent total is now **16 modules, 68 printed axiom checks, six axiom-free**; no sorryAx.

## Final source additions

D2418/PaperIIAliasSyntax2418 independently replayed successfully against the now-rebuilt actual BinaryPVFOL, checking actual model interpretation for formed aliases. This brings independently replayed totals to 17 modules, 70 axiom checks, six axiom-free.

ROOT2423/T2NativeAssembly2423 combines the exact candidate native IO-US source, actual strict Cook coordinate transfer, actual BinaryTDec bridge, true universal-bounded transfer and ordinary bounded induction with explicit StrictCompiler and BoundedVerifierClosure hypotheses. Scope: even after compilation, the new theorem gives only IOUS + those two interfaces (and separate P≠NP for independence). The NP=coNP-to-formed-verifier and native arbitrary fixed-matrix Cook compiler obligations remain missing. Reviewed signatures match the intended source lemmas; a missing SourceMarkerClosure opening and local Bits alias may be needed for elaboration (reported to author). The assembly has not been kernel-checked.

## Final native theory replay

Root's separately completed 54-module frozen syntax dependency replay made the actual archived BinaryPVInheritedInduction available. Independently compiled ROOT2423/SevenNativeTheory2423.lean after its explicit-Nat numeral elaboration correction; all 16 printed axiom checks pass with ordinary Lean foundations only (no sorryAx). This establishes the actual bounded PIND instance formula semantics, standard model satisfaction for declared PVPlus/S2Plus/T2Plus classes, and real finite Derives soundness/nonproof/independence and inclusion lemmas, not realization of the requisite positive models. The final independent audit totals **18 modules and 86 printed axiom checks (six axiom-free)**. T2 assembly author corrected the previously flagged SourceMarkerClosure/Bits opening; native T2 assembly remains unreplayed.
