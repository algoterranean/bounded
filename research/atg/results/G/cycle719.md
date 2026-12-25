# G719 — Actual fair81 same-universe source closure and checked 85-record support repair

Loop60 works on the independently checked R710 fair81 conditional source prefix (G711). The purpose is to complete actually present missing literal source roots and test precise support extension/repair, not to claim that a finite SAT witness proves the cofinal target. No synthetic geometry.

## 1. Exact closure scan relative to existing named terms and atoms

`experiments/ground_stage/repair719.py` reads the actual fair81 complete variables/terms/record metadata, exact actual CNF and checked model, and the authentic structural source basis `u702_fair5_source_basis.json`. For every actual named term application t=f(args), look up its **literal prior-formed term-definition schema**, substitute its actual named arguments into the exact source AST, and require:
* the left side is exactly t;
* the actual right side is already a named ground term, so its unordered equality atom is already present in the full equality CNF;
* that exact defining formula is not already asserted as a root.

This is an explicit finite scan of actual source formation schemas, not evaluation by standard semantics or an externally inferred arithmetic fact. Exactly four such missing root instances were found. Every one of their existing equality atoms is false in the checked 81-record model:

| atom ID | actual source schema | missing ground equation |
|---|---|---|
|1045|J06.formation.Finder694ParserB.def|Finder694ParserB(c,c,c)=c|
|2830|J06.formation.Finder694ParserB.def|Finder694ParserB(c,Pstar694(c),SmallClock606(c,Pstar694(c)))=SmallClock606(c,Pstar694(c))|
|8026|J06.formation.PredRec606B.def|PredRec606B(c,c)=c|
|8165|J06.formation.u702_1ff4caad8dff2257d71a6760889edf4cb0b81e2f444d42e05b4b389d63b64624.def|that actual prior-formed nullary term =0|

The first two are the genuine same-universe source omissions already diagnosed in the separate 30→32 branch by G711/R710; fair81 did not itself include that separate branch. The latter two are additional actual projection/zero formation instances missing here. All four require no new terms/variables/gates. The scanner also checks missing existing-atom literal recurrence **bound** roots (z≤b), finding none of that restricted class. All eight existing Wshort606(c,t) calls have their exact direct bad-type exclusion roots and Wshort=1 atoms false in the old witness (2,1,Pred(c),Pstar(c),T598(c),0,c,generated nullary zero). This means there are no missing exclusions *among Wshort calls already present in this term universe*; it does not mean all unary terms t(c) have been excluded. Guarded recurrence base/step instances and new RHS terms are not covered by this unit-only scan.

The scanner records each genuine exact schema ID, formation code, literal substitution and existing equality ID, retaining conditional review label; literal schema/substitution and review registry are validated. Append exactly those four positive equality root units (IDs 1001221..1001224) to the unchanged fair81 stage. The new branch `experiments/ground_stage/g719_target85/` has 85 records, 8,220 variables, 1,001,224 clauses, same 127 terms and stable IDs. Parent and delta metadata/hashes retained. It is a **selected literal closure branch**, not a claim that the next fair enumerator tick emits these in this order.

## 2. Actual complete conditional stage repair is satisfiable

R710's existing native libz3 Boolean solver completed the exact 85-record CNF under the explicit 90s outer resource cap. Its persisted full model was literal-checked, SHA256

    943d3041fa9a4f278a361a5a787107dfbad506f75efc301b63040c0a5d523f34

for the emitted stage CNF. Independent `check719.py` checks full old DIMACS prefix, unchanged term/variable metadata, exact old record prefix and new manifest/review digests, all source-record hashes, the exact four new literal unit rows and all 1,001,224 signed clauses. It also decodes the symbolic equality/function/relation constraints and verifies all actual formula roots on the new assignment:

    127 named terms, 68 equivalence classes,
    115 function keys, 11 relation keys, 76 formula gates,
    all 85 original formula roots true.

This is a complete Boolean satisfying assignment of the exact **conditional** emitted stage. No source-proof authentication upgrade follows from SAT. It induces a fresh singleton support/marginal tensor on every finite scope and any finite genuine syntactic gate enrichment (G695), without claiming preservation of the old singleton.

## 3. Exact forced old-moment obstruction and new singleton

Adding four genuine unit roots forces at least their four previously false old atoms true. More is certified by actual unit propagation on the full enlarged literal CNF. `check719.py` generates clause-ID unit reasons using occurrence lists and remaining counts, then independently replays each literal reason against the exact old+new actual clauses, requiring the designated literal unassigned and all other clause literals already false. At the end scans all clauses to verify no unresolved unit/conflict remains. All inferred facts agree with the new full checked assignment. Certificate `g719_target85/g719_unit_certificate.json` retains exact old/new DIMACS bindings, all actual reason IDs/literals, old values of changed facts, and counts.

Actual replay results:
* **663** forced unit literals; largest clause used in the reason trace has width **4**.
* **37** of those forced literals disagree with their previous verified fair81 singleton values, including 1045,2830,8026,8165 and stream actual direct bound atom3109.
* Exact changed forced literals (all positive in this recorded trace):
      1045,2830,8026,8165,939,967,974,1054,3641,3970,5268,6839,
      3109,3646,3975,5273,6844,7399,7817,7829,7913,6792,7078,
      7181,7849,8162,7799,6789,815,5865,7910,7937,7075,7180,
      7848,6911,6916.
* The actual newly found full Boolean model changes 49 old atom bits in total. No optimal edit count is claimed; at least the 37 certified singleton changes are necessary for every new full model.

This is also an exact local support inference, not merely a solver-model comparison. In any nonempty coherent G695 support system on scopes of size≤K for K≥4 (with actual relevant literal clauses), an asserted unit forces its singleton support. Each replayed reason clause's other literals are already forced false by earlier singleton supports and exact projection, so every tuple in the full reason scope must satisfy it by forcing the remaining literal true. Induct through the recorded trace. Consequently any such support system must revise those 37 old singleton moments, regardless of how its other higher-scope tuples are chosen. A purported extension preserving the old fair81 singleton everywhere is impossible. A different full singleton exists, as §2 shows. This rules out a fixed-old-moment extension strategy for this exact new source closure; it does NOT rule out cofinal existence of independently chosen supports or give a contradiction to the actual enlarged stage.

## 4. Finite source completion as a harmless cofinal enumeration normalization

For an arbitrary finite actual stage it is sound to add all available literal prior-formed term definitions whose substituted RHS is already named, and available literal bound clauses with already named relation atoms, in the above exact manner. The number of candidates in these two schema classes is at most the number of named term applications, and no new terms are introduced. Full equality/function/relation congruence over existing names remains intact; each added unit is an actual source ground instance. This provides a principled same-universe closure pass rather than relying only on heuristically selected missing values. Applied before asking for a new support/model, it avoids arbitrary interpretations of already representable missing defining roots.

Moreover on a genuinely fair actual source sequence of the R702 kind, each such selected root already belongs to the eventual ground union. For each original finite stage plus finitely many such closure additions, some later original fair stage contains all their actual ground formulas by fairness. Conversely augmented stages contain the original ones. Hence adding these passes preserves the all-stage satisfiability criterion of PI203 (up to stable syntactic renaming if record order differs), provided authentic source/provenance and all genuine other constraints are preserved. This is an exact cofinal **normalization of the source enumeration**, not an extension theorem for satisfying assignments: the 37 forced changes exhibit why a chosen old support cannot in general just be carried along. It gives no bound on newly named RHS terms, other guarded recurrence roots or induction witnesses, and does not prove every subsequent closure SAT.

## 5. Reproducibility and scope

Artifacts in `experiments/ground_stage/`: repair719.py, check719.py; g719_target85/manifest.json, review.json, stage.cnf, delta_manifest.json, delta_clauses.json, model.json, g719_unit_certificate.json. Exact source-schema/ground substitution and registry checked before the unit additions, complete literal/delta/model/quotient check plus independent unit-reason replay afterwards. Existing R710 81-record source status and all added roots remain conditional on the existing paper/source provenance regime. No ordinary evaluation of the fresh symbolic c, no changed native verifier/clock, no cofinal support construction under P≠NP, and no new independence theorem for fixed quadratic L₂.
