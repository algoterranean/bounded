# L2597 — correction to L2589 and effective finite-query repair

## Critical correction (fully kernel checked)

The L2589 sufficient premise `SurvivorEscape` quantified over arbitrary literal arithmetic graphs that are total and unique in all models of PA. That is not the same thing as a PA-provably total recursive/Σ1 computation graph. In particular, arbitrary first-order formulas can totalize potentially partial computations by using a non-effective negative branch.

`Totalization2597` builds the actual literal graph:

* if a covering Bad rectangle bound exists, return its least value;
* otherwise return zero.

This graph is total and unique in every genuine PA model by literal induction and classical excluded middle. Under P≠NP the standard model has a covering bound for every rectangle, so this graph always returns a standard covering bound. Consequently the old escape hypothesis cannot hold under P≠NP. In fact the exact theorem is

`old_escape_iff_PeqNP : SurvivorEscape ↔ PNP.Complexity.PeqNP`.

Thus the previously advertised conditional opposite PA-model pair from P≠NP plus unrestricted SurvivorEscape is vacuous. Do not present it as a substantive conditional independence result. The L2589 equivalence between absence of positive PA models and all-model totality of the **specific partial-search least-window literal graph** remains correct. The error was the unrestricted quantification over all-model-total graphs and the unsupported identification with provably recursive totality.

## Effective-relative repair (fully checked)

`PaidGraph2597` introduces an explicit indexed finite-test syntax Paid(f): arithmetic comparisons, the actual historical L2581 Bad query, Boolean connectives, substitution of arithmetic terms, and bounded numerical quantifiers. There is no arbitrary literal truth atom, no unbounded quantifier constructor, and no unrestricted classical default mechanism. The actual historical leastWindowD belongs to this finite-test graph class (axiom-free `paidLeastWindow`).

`PaidEval2597` supplies an executable Boolean finite-list scan evaluator of this syntax relative to a fixed oracle for the actual native Bad predicate, and checks its exact standard-model semantic equality for every Paid syntax tree and every input environment, assuming the oracle gives the actual Bad Boolean answer. The native Bad relation has already been reduced to total deterministic explicitly bounded scans in L2581; a separate kernel proof packaging all these scans into one standard primitive-recursive executable oracle and into literal pure-PA Σ1 normal form is not supplied here.

The repaired sufficient condition `PaidEscape` quantifies only over all-model-total graphs with an explicit Paid syntax certificate. For each such graph find a standard rectangle size K and its proposed bound B, with a genuine historical solver code e<K and positive degree d<K surviving every z<B. If no PA-positive model existed, the actual paid leastWindowD would be total in all models and would refute the premise. Therefore `pair_of_PneNP_paid_escape` yields opposite genuine PA models under external P≠NP and this repaired premise.

This is a narrower, operationally grounded sufficient condition; **no derivation of PaidEscape from P≠NP or credible complexity conjectures is known**. It is not asserted consistent under P≠NP merely because the earlier trivial totalization no longer automatically belongs to the class.

## A proof-sensitive true-universal robustness theorem

`GuardedTruth2597` proves `paid_escape_guard_positive`: under PaidEscape, a positive PA model survives any given true universal assertion saying that a paid finite-test predicate has no violation. The argument is actual bounded dovetailing, not arbitrary non-effective default. If every model satisfying the assertion were negative for D, then for each model and K a search can eventually find either a finite violation below a paid bound B or complete Bad rectangle coverage below B. The least such B is an explicit paid graph, unique and total in bare PA. In the standard model there is no violation, so this graph covers the entire Bad rectangle, contradicting PaidEscape.

This extends to finite true paid-universal assertions by combining violations; a full compactness/closure transfer to every true Π1 sentence has not been checked. In particular do not identify the Paid syntax relative to the native Bad atom with pure-PA Σ1 syntax until the actual arithmetic computation certificates have been normalized. The distinction between bare PA and PA plus all true Π1 remains important.

## Verification

All four new modules passed Lean 4.26.0 against the exact local prior chain and pinned native archive. Explicitly audited declarations: 19, two axiom-free, no sorryAx. Run in order: Totalization2597, PaidGraph2597, PaidEval2597, GuardedTruth2597 via run.sh. Existing source and receipts unchanged. This cycle corrects an overstrong/vacuous premise; no unconditional independence or new credible-assumption independence is claimed. No commit or push.
