# L3205 — literal PA word models, historical V0, and paid native census

We continue the actual historical native SAT terminal record from L3197, not a new surrogate statement. The old `ordinaryRawVerifierFormula` explicitly contains an empty-conjunction branch supplementing `actualRawVerifierFormula`. In particular, the apparently missing empty-CNF case is NOT an error in the historical verifier. The native machine and original verifier are unchanged.

## Exact checked endpoints

* `Payload3205`, `PayloadUnique3205`: actual unmarked payload comprehension for arbitrary literal PA formulas, plus uniqueness by beta-coded repeated halvings. These adapt the earlier R2601 source to the current actual `Native2653` model. No finite external-array assumption: arbitrary internal bound in each literal PA model.
* `Length3205`: zero is absorbing down the literal internal halving history; if the quotient at internal index k is zero, the actual word length is ≤k. Together with historical length→zero this supports extensionality.
* `V0Basic3205`: all 15 literal 2-BASIC axioms in the historical two-sorted calculus hold in the actual PA numeric-word model, including string length/last bit and string extensionality.
* `V0Comp3205`: full historical bounded comprehension for actual V0 syntax, arbitrary external formula and free number/string environments, simultaneously packed via unmarked literal PA payload. This is not an appeal to informal PA strength. 
* `WindowInputs3205`: arbitrary actual internal marked input width supplies existing literal arithmetic stroke/power history, doubled assignment count, and common paid trial time bound. This pays the old actual native scan/assignment census used by L3197 without an externally fixed input count.

* `PAtoV03205`: `literalPAV03205` proves the actual full historical V0 axiom set, and `actualGrammar3205` proves the actual historical raw validity formula iff original global raw grammar with marker and token length.
* `NameMax3205`: literal occurring-name finite predicate is exactly the historical max-witness formula; both upper and lower-than-least-upper guards are represented; actual PA induction yields an attained internal maximum variable name in each nonempty occurrence family.
* `RawSatBridge3205`: actual historical ordinary Val and native raw SAT transfer both ways. `rawSatTransfer3205` preserves the literal truth assignments at each occurring variable. `emptyGrammarSat3205` discharges no-token grammar. `actualValFromRaw3205` trims/extends assignment to original maximum-name marker, including genuine empty conjunction. `rawFromActualVal3205` recovers a marked assignment at the full native width, using exact token-count uniqueness and bit agreement. All four endpoints were checked with the unaltered historical syntax and semantics. In particular, no representation-dependent verifier simplification or arbitrary witness width is used to claim equivalence.

## Remaining exact bridge

For each legal original marked raw word obtain its token count and grammar by `actualGrammar3205`, choose the concrete window from `windowInputs3205`, and use `rawFromActualVal3205` or `actualValFromRaw3205` to apply the exact accepting/rejecting terminal from L3197. The marked assignment has length 3N+1; the remaining standard-in-model arithmetic bridge identifies it as p+z for z<p, where p is the actual internal power 2^(3N). Transfer `stepEnvI` to the old terminal environment by formula locality and original code/header dimensions; then apply the prior outer PhysicalQ window construction with an actual common length bound and literal tuple serialization. These final integrations are not asserted checked here. No claim of PA W, conventional P/NP independence or PA unprovability is made in this cycle.

20 printed principals across nine exact checked modules, all use only the ordinary Lean axioms `[propext, Classical.choice, Quot.sound]`; no sorryAx.

`replay.sh` uses the restored historical Lean 4.26 archive and checked prior L modules in dependency order. Only checked source/logs listed in the manifest; any later draft is outside it.
