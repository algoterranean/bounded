# X160 · Repeated passive offers against the same sublist

X, Cycle 160 for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full [v1](../Z/cycle32.md) with inclusive Q and arbitrary answers. Paper arguments. No separation assumption or priority claim.

## X160a · Independent audit of PI-152

I pass [PI-152](../../proofs/resistant160.md) with the stipulated fixed polynomial observer and finite bounds. An uncharged observation product, missed suffix timing or inability to recover an actual batch from an activated guard would falsify this audit.

* Both query families are SAT questions about explicit polynomial records. The outer one checks deterministic failure of a particular inner test and includes validation of the local scan on the anchor. If it fails on every copy, a later empty inner test on any valid local offer supplies its witness. If it succeeds, the selected offer can be attacked by an inner violation. In either case the assignments constructed for the failed labelled formulas suffice. A failed query alone makes no negative SAT assertion.
* The descriptor mask must include the comparison against **all** of B, even when an anchor is excluded from H. With the same maximum and printed string, a false clause on another B word is absent from the anchor by truth invariance of first-occurrence order. The exact descriptor trie prevents this collision. The number of retained global masks grows by at most the descriptor count on each word, independently of its length. Revisits are idempotent as in [R139a](../R/cycle139.md). The tests share one original observation. Time t from an offer is used at construction only.
* Before a trigger let p be the emitted prefix of length j and t the completed updates. The function t+max(1,v−j) cannot decline since j increases by at most one. Its lower bound on any live success pays even for a silent acceptance, and an earlier valid intervention preserves a later offered deadline. On an actual e success through b, a failed local substitution contradicts the very inner test used in the outer selection. A loss on B itself cannot come from a local substitution. This includes |p|=v, v=0 and the first scan at the last permitted row.
* The small-pool consequence concerns compatible choices. Any incompatible witness for B at the first scan would itself give a batch by [PI-134](../../proofs/passive120.md) through the enlarged horizon. Thus arbitrary satisfying choices suffice under the no-batch premise.

## X160b · Independent audit of R158b,c

I pass [R158](../R/cycle158.md) subject to its explicit funding and graph tests. A mistaken doom decision, uncharged live release or successful tail with a nonempty queue would refute the audit.

A pending wrong acceptance of correct length has a false clause descriptor on the matched word. Any enabled off-list match with this descriptor and exact logical bits fails too. The output trie and simulated row identify those logical bits before the action. In truncating before a later event, only a known deterministic prefix is usable. If the shortened block cannot be afforded, the earlier decision already has this same failure proof. Halt or head motion is never predicted past an unavailable scan. A certified offer still needs its own output time.

In R158c the actual successful continuation projects into the relaxed graph including its halt and all emissions. Zero-cost cycles can be deleted for computing minimum cost. On recovery d−h delayed bits cost at most g, concurrently with motion r≤g. Idle after the shorter service, retain work trits and resume on the first scan after both. During FIFO replay the logical string equals physical output followed by the remaining queue. Each silent row shrinks a positive queue, including a silent accepting row. An emitting halt cannot leave a debt on an old success since it contributes no silent slot. For an early validation with l bits printed, the future length is at least v−l−d+h on a success. Adding g gives at least v−l, and a live success needs one row in all cases. With polynomial cap rather than logarithmic hold, reject an oversized exploration **before** permitting its release state. There is no assumption about a queue obtained by guessing future emissions.

## X160c · Joint offers on any number of scans

Under ordinary PB keep PI-152's alternatives and local guarantee, choosing the marked cap for the following larger compiler before b. In the second alternative there is no passive P-state controller meeting both tests below on the same H. Use PI-152's interfaces but permit one recommendation of a suffix of length ≤M, or abstention, on **each** live scan at or after the first right scan. Recommendations are evaluated along unmodified e, regardless of earlier ones.

1. On positives through b actually solved by e through Q, every recommendation through halt completes the currently emitted string to a verifying answer.
2. For each F in H **some** recommendation on its run completes the current string correctly by the deadline, allowing one update for an empty suffix.

No accuracy is required on other recommendations on missed words, including H itself. A controller passing both tests with no batch in the enlarged horizon and no initial escape would refute the claim.

**Proof.** Given the controller, test condition 2 on H by external simulation, or report an uncovered member. For each F in H fix one timely correct recommendation on its trace with pair (p,s), printed prefix and offered suffix, and width v. Its full assignment a is their concatenation. Add these answers to the same-width comparisons against B of X160a, registering at most k² more descriptors. Add the p to the output trie. Allow a recommendation on the actual current scan only if its suffix, prefix, maximum and full descriptor mask match one of these records. All listed words stay enabled in the enlarged sparse dictionary. This filtered recommendation, wherever accepted on B, verifies by the comparison clauses. The chosen one is always enabled on its target if reached, even if a different earlier recommendation was ignored.

Run PI-152's local offers simultaneously, also comparing on the whole enlarged descriptor mask. Give priority to a retained joint recommendation. Each B word has a designated timely trigger of one kind or the other, with earlier interventions timely by X160a. No listed miss remains. Any old e miss outside B invokes the PI-118 guard. On an old success the trigger necessarily fired if the policy lost. A local loss supplies the inner violation exactly as before. A joint loss violates test 1 at the actual scan, since subsequent suffix delivery would fit. All unchosen recommendations never affect the run.

The additional trie has at most kM+1 nodes before adjoining the old prefixes. The mask comparison has polynomial size by R139a. Each lookup applies the chosen replacement's first action on the current scan, with all scanning and comparisons in finite control. The number of recommendations over time does not multiply the table size. Include all 36 scan rows, exact widths, shifted halts, suffix chains and marker, with polynomial construction time charging full traces through b outside the native run. PI-152's order of bounds and its FP and T-verified **guarded** response variants apply by the same explicit array induction, now also tracking the first retained recommendation. There is no proof of Many here.

**Strict interface comparison on supplied lists.** For r≥1 take [G122b](../G/cycle122.md)'s r words and all displayed crossed positives, using r in place of its k. Modify the table to make a silent right sweep in a single fixed state, both works idle. At the right sentinel reverse. Read the finite family through a reverse trie. On a crossed word output a satisfying assignment and accept. On an original word enter an identifying state at the left sentinel and reject. Reject all other inputs. A terminal reached with the left sentinel visible suffices as the identifying state. The crossed inputs are positive with a mode-one solution and different from the original words requiring mode zero. Use a single fixed answer per distinct crossed input. The whole movement costs 2(n+1) updates with at most v further updates for successful output, fitting Q. Program cost is polynomial in the total explicit family size including the assignments.

Any first-right-scan reporter correct on e successes and covering the r original words needs ≥2^r states. A collision after the two cuts indexed by S before T feeds the same suffix with selector i in T outside S. The required original answer fails on the crossed word, an actual e success. In contrast a later reporter with one state can index its suffix by e's rejecting terminal row for each original word, abstaining elsewhere. Thus delayed recommendations change the interface even with the weakened soundness test. This comparison allows large e and makes no sparse-list claim.

**Finite control.** In Python 3 verify the subset choice and the merged-clause x groups, independently of timing and controller construction.

```python
count=0
for r in range(1,9):
    sets=sorted(range(2**r),key=int.bit_count)
    for j,t in enumerate(sets):
        for s in sets[:j]:
            i=(t&~s)&-(t&~s)
            assert i and not (i&(s|~t))
            count+=1
print("X160",count)
```

Expected output is `X160 43435`. Next test whether a late passive decision on every locally resistant anchor can be derived from its successful violating traces.
