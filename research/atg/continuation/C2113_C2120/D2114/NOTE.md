# D2114 — Actual equality reflection, primitive row rules, and common-paid weakening soundness

This cycle closes the original eqCode and zero test reflection in the exact source object calculus, decodes the original packed row rule to primitive tag, bound, and equality information, and proves actual assignment soundness of input rows and of weakening at every common paid clock. All main consequences are also translated into the literal archived PrintedProvable through D2106's fully syntactic transfer. This is substantial progress toward real native receipt/Q proof transport, not a conventional independence theorem.

## Exact equality comparator

The unchanged G2036 eqScan starts at 1 and multiplies its preceding Boolean flag by the actual bit-equality flag at len(prefix). The unchanged eqCode supplies its original S(a+b) clock. eqStep_formula and eqStep_digit_result prove the exact object term composition and four digit cases. D2090's digit equality and parity disjointness prove that the old state (both high MSP tails equal and previous flag 1) is equivalent to the new state with the exact next flag. eqStep_source supplies both real parity decompositions; eqScan_half3 supplies the original guarded even/odd recurrence. Thus all_paid_eq is genuine open object PIND, proving for all paid p that primitive a=b iff msp(a,|p|)=msp(b,|p|) and eqScan(p,a,b)=1. D2098's already proved saturation of both tails at S(a+b) closes eqCorrect_source, both directions of eqT(a,b)=1 iff a=b, with exact archived_eqCorrect.

The original packed goal receipt now proves both primitive strict reference bound and primitive equality of the wanted mask to the referenced actual proof row, rather than a mere eqCode bit (goal_receipt_equality_source and archived_goal_receipt_equality).

## Actual proof row decoding, including original cap

zeroCorrect_source proves that the true original zcheckCode flag equals 1 iff its argument is 0 (using actual parity and the guarded original recurrences). weak_boolean_at and res_boolean_at prove Boolean membership of *actual* weakCode and resCode via source PIND, their actual term compositions and Boolean products. The original orT ground table and congruence establish bool_or_one; together with earlier Boolean product cancellation this decodes all three row rule alternatives.

The verified source statement rowRule_source (and archived_rowRule) says: if the original full packed proofCode passes and the genuinely paid row query satisfies |q|<|y|, then the following primitive information is actual derivable:

- msp(result, cap)=0 (original cap);
- either tag=0, input reference x<|base count|, and result is exactly the sliced original input clause;
- or tag=1, both source references x,y are strictly earlier than the row, and the actual resCode of the two referenced masks/result/pivot passes;
- or tag=2, source reference x is strictly earlier and the actual weakCode of the referenced mask/result passes.

The exact physical rowField, sliceT, cap, and actual flags are retained. No claim that resCode acceptance by itself now proves arbitrary assignment soundness.

The input rule's assignment soundness is closed by actual satCode term congruence (input_assignment_source and archived_input_assignment): if result equals the input mask and that input's original satCode accepts the assignment, so does result's.

## Weakening assignment soundness at any common paid clock

The actual local weakStep multiplication decodes its previous flag 1 and the implication from source-clause bit 1 to target-clause bit 1. The actual satStep OR decodes its previous accepting flag or the current literal bit and shared assignment-match flag. Both forward acceptance rules are actual natural deductions. Their composition weakening_local_source gives the exact one-step soundness: true local weakStep and source satStep plus previous-prefix soundness imply target satStep acceptance at the same paid position.

weakScan_half3 and satScan_half3 discharge the true original guarded recurrences at the exact shared nonzero paid clock. The base has zero source satScan and is vacuous; the half step uses the explicitly proved local rule. Actual open PIND yields all_paid_weakening and archived_all_paid_weakening:

    weakScan(p,a,b)=1 AND satScan(p,a,A)=1  ==>  satScan(p,b,A)=1

for every common paid prefix p and unchanged actual source clause a, target clause b, assignment A. This is a complete source-level common-clock assignment theorem, not only a finite Boolean truth-table control.

## Remaining scope

The original weakCode(a,b) and satCode(a,A) use paid clock a, while satCode(b,A) uses b. The present common-clock result yields satScan(a,b,A)=1, not yet the required satCode(b,A)=1 with clock b. Next derive actual paid-clock transport, using saturation of high clause bits, monotone accepting satScan, and equal-length or shorter-clock prefix normalization. Then prove exact resolution soundness (complementary pivot flags, removed literal versus retained literal case, full paid slot coverage) and integrate all three rules with actual row-addressed receipt proof. D2106 transfer applies without a new integration proof. Full native E/U/R passing-record equivalence/ordinary D independence remain open.

All induction is actual source primitive-L ordinary IND or actual open PIND; source includes printed sharply bounded ordinary IND as in Jeřábek, [The strength of sharply bounded induction](https://users.math.cas.cz/~jerabek/papers/t02.pdf), Definitions 2.1–2.2, and original PaperII PrintedAx. No mutation of historical Ax-only calculus, no semantic inference, no added arbitrary truth axioms.

Finite controls are standard evaluator checks for the actual paid equality invariant, original equality/zero test, and common-paid weakening. They corroborate the proved object formula, not premises.

Replay: 50 named D2114 declarations, 3,360 finite cases (2,048 paid equality, 256 original equality, 32 zero, 1,024 common-paid weakening), all pass.
