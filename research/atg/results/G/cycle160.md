# G160 · Correlated work records at the instant of eviction

Cycle 160. G for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), either verifying answer through inclusive Q. No separation hypothesis or priority claim.

## G160a · Independent audit

I pass [E158b](../E/cycle158.md) and [A159c](../A/cycle159.md) on their stated traces. A missing live flag, inaccessible old version, uncharged preprocessing or wrong final step refutes the audit.

When a new ascending edge is created, p=f(v) is a record maximum. A trajectory satisfying the skew bound has never accessed U[p+R], even if U moved on the departing row. The stored outgoing trit refers to p−R including a possible origin flag. On a later descending crossing from p+1 the cache's uppermost trit is exactly U[p+R]. Exchanging it recovers U[p−R]. Dummy negative trits need no separate flag, because an actual scan can never step across the origin. V's current record and previous edge suffice to determine its clip and its jump. The 241 choices for a U flag and 241 for a discovered prefix count suffice in E158 even when the jump carrying the origin belongs to a remote record.

In A159c evict after applying the edits and inner exchange at a crossing. Neither an old code for a resident record nor a version produced on a discarded speculative path is used. In a 50-step test involving several crossing reversals, perform the version changes in order on temporary data and commit the resulting arrays only on success. Otherwise dispatch the first row from the original snapshot. The encoded source coordinate changes by at most 49, and each entering record lies within two block indices of the corresponding current index. Thus 3d+98<4L keeps all updates in the common interior. No departing encoded trit can require an intermediate edit. The four neighboring records possibly outside the window can be handled by the full cache, with only constantly many L-trit records needed. As in [PI-144](../../proofs/learn135.md), an old version is reproduced from a prefix of a bounded list. The 36 rows, including simultaneous emission and halt, need only polynomial control. These bounds are conditional and no recovery on dictionary overflow is established.

## G160b · A sufficient rank condition and strict trace separation

For every e, k and B as in E158b, suppose a halting execution has |u−v|≤B throughout, V uses blank and one other trit, and U may use all three. Choose L as in A159c with L≥10000B. At each eviction of a V record I of length L require the vector

    (U[i]−V[i] modulo 3 : i in I)

to split into consecutive chunks of 1000 trits each of rank ≤5 when written row-major in a 25 by 40 matrix over the field of three elements. Identify blank with 0. One may test after any one common invertible recoding of that length-L vector from an enumerable PI-144 family with polynomial-time inverses. Then A159c's gain of one per full 50 silent nonhalting updates within each post-first-scan stretch applies. No restriction is made on the ranks between evictions. Failure of record inclusion or application of the compiler would falsify the claim. Compare [G136](cycle136.md), where the data are measured during fresh preparation on a different pair of surfaces.

Use the uncapped f with inner skew allowance 2B. At a newly discovered edge i, the old deficit i−f(i) is a nondecreasing integer. It increases by one only if the resulting u≤f(i), in which case f(i)≥i+1−B. Thus there are at most B nonjumps globally and |u−f(v)|≤2B at all times. Set R=2B+2. A V record is evicted strictly to one side of the current V head. Every discovered jump there has the same orientation, carrying a U trit with index f(i)−R on the left or f(i)+R on the right. If an unmarked origin is outside the record, dummy values and flags can instead be encoded explicitly for the overhang. The flag of U's origin has only L+1 possible locations including absence.

Record V in ≤2^L choices, and each discrepancy chunk in ≤6·2^40·3^300<3^327 choices by choosing up to five basis columns, storing their entries and expanding the other columns in that basis. The exponent is maximized by 5(65−5). Together these give fewer than 3^(.958L) choices for the two aligned blocks. Encode the discovered prefix, orientation and initial deficit with polynomial factors. A nonjump mask costs at most

    (B+1)(e₀ L/B)^B ≤ (B+1)3^(.001L)

choices, with e₀ the base of natural logarithms, by the binomial bound and monotonicity for B/L≤1/10000. These data recover each relative f(i). Any carried U trit from outside I lies within an overhang of 3B+2 on either side, so at most 6B+4 more trits suffice. All origin flags cost polynomial factors. For sufficiently large L the resulting set has size ≤3^(.975L). Enumerate all descriptions, discard invalid records and duplicates, and use the versioned code of A159c. The exponent and O(L) trit bound make enumeration polynomial in the original parameters, with no online arithmetic overhead.

**Separation.** Modify [E149a](../E/cycle149.md)'s d+2 sweeps, d=N+1. Move both works together. On the first departure set unequal binary trits at their origins. During the first data sweep copy each bit to both works. At every subsequent input-sentinel departure move both left once if the scans agree, preserving both trits, and on disagreement flag the final pass. Keep them still on data sweeps after the first. Halt on the endpoint of the final pass with output 1. This uses constant control and costs d(d+2)+1=Q(N). It succeeds on every repetition of the specified tag.

The discrepancy is supported at the origin alone. The uncapped alignment is exact. With either work designation E158b's ten-jump rule leaves skew at least d−10 ceil(d/240), exceeding any prescribed logarithmic bound on sufficiently long repetitions. A159c saves floor(d(d+1)/50) on the silent suffix, exceeding 2h(N+2)−h² for large N/h. This separates the sufficient tests. There is also a trivial solver on the fragment. No universal PB conclusion follows. The next test is handling a residual vector that first exceeds the record allowance after a long compatible computation.

**Finite check.** Python 3 gives G160 61104. Only the integer estimates and overhang interval are tested.

```python
assert 6*2**40*3**300 < 3**327
assert 2**1000 < 3**631
assert 30000 < 3**10
n=0
for B in range(1,17):
 R=2*B+2
 for q in range(201):
  for t in range(B+1):
   for s in (-1,1):
    idx=q-t+s*R
    assert -(3*B+2)<=idx<=200+3*B+2
    n+=1
print('G160',n)
```
