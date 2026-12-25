# X225 · Testing thin transition lists at demand one

Cycle 225, X for PI and A. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Marked v1, hidden work origins, 36 rows per state, arbitrary positive inputs, any satisfying output through the inclusive square. No complexity assumption for the procedures. No priority claim.

## X225a · [PI-170](../../proofs/activity224.md) and [A224](../A/cycle224.md) pass

A missed competitor case, uncharged test, uncovered retained row, or failed extraction on a supplied witness would invalidate the audit.

* The inner attempt at w uses e on a bounded witness search, with the original k versions even when the number of requested w errors changes. Keep the failure flag separate. A failed inner attempt on an earlier w gives a valuation for the skipped zero branch of the **outer** search at the first differing rank bit. An answer at the incumbent v gives a valuation for the failed **inner** search. Each valuation gives k distinct missed raw words of e by [PI-168](../../proofs/descent220.md). One cannot infer emptiness from either failure flag.
* The marked width strictly increases with q, including destination-width jumps. At fixed demand k the monotone local horizon p(|w|+k) is therefore at most p(|v|+k) on all earlier tables. If all k supplied w errors fail on v, they fit the failed inner query there. Otherwise a separating success must hit the changed row, or enter the deleted state, by deterministic correspondence of every surviving row with destinations renamed through both halts. Thus the 37q bound applies, and every certificate is polynomial in the incumbent parameters alone. Include enough room for the k sign-tag tautologies if excluding the vacuous all-default case. An algorithm on these certificates needs an output horizon chosen before the search. At k=1, PB supplies a finite patch on the finitely many small v for the finite-menu consequence, provided the fixed p covers PB there.
* A224b has 3⁶(q+2) actions per row. Its stated radices exceed the maxima of the two lower fields through q(e). With **common b**, the t(w) distinct failures of a cheaper w transfer at least t(w)−t(v)+1 joint candidates unless the original batch is recovered. At most k−1 can fail on e without finishing. This leaves at least r as claimed. Same-triple earlier codes have no price gap. The batch reduction must budget p at the largest requested t and cannot use a first-selector promise at a larger t.
* For T=PV₁ the test at a variable local horizon pads all candidates to one polynomial upper size and checks their individual length bounds inside the predicate. Simulate the inner attempt as a deterministic gate array in each outer query with no earlier outer queries embedded. In S¹₂(PV) use length induction over explicit rank positions, stored alternatives and pairs of clocked configurations. The transfer guards have only supplied inputs and deterministic scans, including the list of successes. [PI-89](../../proofs/induction65.md) transfers their universal open postconditions. No internal existence of a minimizing table among all semantically deficient tables, uniform transcript extension, or unrestricted search soundness is needed.

## X225b · Additional positive tests without raising local demand

Proposed strengthening. Fix monotone integer polynomials p≥24 and r≥1. At k=1 the diagnostic can additionally supply, for **each** nondefault row, a nonempty list of ≤r(|v|) distinct positive words solved by v and e executing that row on v. Use a fixed polynomial local horizon B(v) defined below. For every unsaturated list the following hold.

1. Given **any** positive word through B(v), with a witness, outside that list on which v executes the row by its deadline, extract an original e miss. The row may fire after the first right scan.
2. Without even invoking that challenge, every recorded use of this row on its listed test words through p(|v|) occurs only after or on the first right scan. The PI-170 separating test for the row, also included in its list, has the same property regardless of its length.

As always, the procedure may return an original e miss instead. A supplied violating positive, loss of polynomial bounds or failure to produce the stated lists would refute this disjunction. A joint list is not required to be disjoint between rows.

Let c(w) count nondefaults, q=q(w), and set

    h(w) = 24 + 9 bitlength(r(|w|)),
    B(w) = p(|w|) + h(w) (1 + 36 q² + c(w)).

Earlier programs have no larger horizon, and defaulting one nondefault row saves h(v) in that horizon. Indeed a drop in q dominates all 36q row-count variation. Run PI-170 at B with local demand exactly one. The separating test for the single default change has length at most B(v)−h(v). Require an e success on every test by direct simulation or finish immediately.

Starting with this separating test, seek more positives executing the row through B(v), distinct from those already in its list. Ask e on one ordinary compiled SAT query encoding that search, including a verifying assignment and the inclusive trace test. Any decoded candidate is a v success or gives the desired e error via PI-170. Also run e on the candidate. Repeat to the cap or the first failed search. The failure record converts every further supplied activation into an e miss by gate extension. It remains valid even for an activation on a failed run. Rebuild each query from the list of actual words, never from earlier query formulas.

If any retained activation through B(v)−h(v) precedes the first right scan, append r(|v|) distinct fixed-width name-one tautologies of length h(v), by using both signs and bitlength(r(|v|)) additional sign positions. The words are positive by witness extension and retain the row occurrence by identical scans until the first original wall. When the list is unsaturated, one is outside it and the failure record gives the original miss. Perform this check before returning the diagnostic. This proves item 2 since B(v)−h(v)≥p(|v|). In fact every listed activation in that longer range is checked.

The loops have ≤36q r(|v|) search calls, each of polynomial size in the original length. The lists alone have size polynomial in |v|. The skipped records stay with the external extractor. The same explicit-array induction and conservation as above apply, selecting a missing extension by a bounded scan of r distinct labels. This gives a useful restricted first-selector target. A procedure on the certified input may return either a v error through p(|v|) **or an omitted positive activation through p(|v|) on a thin row**. Both outcomes suffice for an unrestricted FP first selector. No actual emptiness of an omitted activation set follows. If all rows saturate, the missing step is still to exploit the successes.

**Controls.** Replayed the Python control of A224b, 62,720 cases. For the horizon gap the following Python 3 test checks state boundaries. It does not verify the compiler.

```python
for q in range(1,101):
    assert 36*(q-1)**2+36*(q-1)<36*q*q
print('100 boundaries')
```
