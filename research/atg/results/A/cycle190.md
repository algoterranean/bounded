# A190 · Charge only changes of positive heads and test the projected ranks

Cycle 190, A for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), inclusive square, arbitrary verifying answers. External paper results. No separation or priority claim.

## A190a · Audit of [D189b](../D/cycle189.md)

Independently verified mathematical result. I pass the bound with the strengthened passive allowance fixed before the horizon and the covering bank fixed before K. A mask outside the count, a lost prefix guard, an invalid multiplicity calculation or a violating sequence on the selected class would refute this audit.

* For each compatible row selection, take the corresponding rich set. Thin to representatives by **full verifying-row families**. A miss of such a family costs one exceptional row to correct. The representative may be chosen arbitrarily. Distinct families cannot share a permanent key. The deletion set C, the sequence of map dimensions and the samples used in the proof are subsequent choices. No prefix is selected after seeing those samples.
* Thin any resulting cover to ≤k rows and label each by one source. For a clause prefix the falsity mask is the intersection of its C mask with its complementary-column mask. On C one partial assignment or inconsistency suffices for all groups. Outside C each zero-dimensional source contributes one bit independent of its fillings. Together with the ≤2g−z extra individual rows this costs ≤2g bits. For each d>0 source the [G165a](../G/cycle165.md) logarithmic cost is bounded by a fixed multiple of d², including d=1 and lower-dimensional images. Retaining one aggregate survivor index costs ≤1+k² possibilities, since survivors decrease along each listed word. The product is polynomial for each fixed a. Disabling a missing mask on an unlisted walk cannot introduce a false offer.
* The success fraction in the uniform affine projection cannot decrease when one asks only for existence of an extension on C. Fibers over that smaller projection have constant size. The rank subtraction gives its codimension since variations on omitted coordinates absorb exactly their column span. For an affine map with uniform independent offset and directions, distinct index images are pairwise independent even when the sampled map may be singular. Counting indexed hits gives the stated second moment, including d=0. Independent maps multiply miss probabilities. A sample missing at most 2g−z families would give a forbidden controller, so expectation is ≥2g−z+1. For d=2(D+1), the factor is bounded by (2^d p_F)⁻¹≤2^(−D−1). The exponential estimate uses t=floor(a²l/d²), possibly zero. The parent tensor plan §176 addresses pairwise sampling for a different EF objective.

## A190b · A common gate on every positive input

Conditional theorem. Use [PI-160](../../proofs/service187.md)'s no-batch protected scout with reserve enlarged in advance. Fix one unary sign convention, p≥1, one X⊆[p] of size ≤g, and a partition of the remaining small names into a **fixed constant** number of buckets. For each clause and bucket retain, in input order, its positive occurrences belonging to the bucket. Let R count maximal runs of equal names in that subsequence, zero on the empty one. Put

    f(C) = max(1, positive occurrences above p + sum of bucket R).

For every passing positive through b with preprinted length ≤p and product of these f(C) at most P=2^g, a single passive gate admits service and the released solver succeeds in the same reserve order as [E188b](../E/cycle188.md). This gate has **no listed-word dictionary**. Consequently a designated failure of this test on a word meeting the two length gates forces product >P, even off list. The factor is at most the positive occurrence factor outside X. It can be one with arbitrarily many copies of the same small positive separated by negatives. A lost passing positive, unsound release or extra register of nonpolynomial size refutes the assertion.

On each complete clause traversal use the entry side as the forward direction. Ignore same-side retreats of a partial literal. The [R185b](../R/cycle185.md) crossing parser gives the sign and small index or large classification on a complete crossing in either direction. For each bucket the reported occurrences follow an edge walk in their restricted order. Store the last reported name and crossing direction. Count one on the first report. Consecutive opposite directions cross the same occurrence, so leave the count unchanged. Equal directions reach consecutive occurrences. If names differ, increment for two forward crossings and decrement for two backward crossings. This maintains the run count up to and including the last reported site, measured from the entry side. On exit across the opposite boundary the final site has been visited and the full run count is exact, independent of orientation. On same-side exit discard. Count large positives by signed crossings. Overflow of any individual count above P bars service, since even a partial tally is bounded by the full clause contribution on a valid word.

Multiply the single current product on a forward clause crossing and divide exactly on a backward one. At each boundary this is the straight prefix product until overflow. It can never overflow on a word with final product ≤P. A full word with bigger product must overflow before the first physical wall service. The separate prefix and static wall tests still apply.

After release use [R185a](../R/cycle185.md) as in E188b. For each assignment to X enumerate mixed-radix choices of one positive option outside X per nonempty option list. Count a new small option at the first positive of a bucket and each change from its preceding name there. Count each large positive individually. Use the resulting order in the forward parser, choosing by remainder and dividing as in E188b, even on clauses simplified away by X. Every positive outside X is represented by a literal with that same name at least once. Thus every model survives some trial. No successful trial gives a false positive. Preserve the original maximum and emit only beyond the prior length. The [A167b](cycle167.md) guard ensures agreement on the entire preprinted prefix or gives a batch. The two work tapes start expendable only after release. Charge the bounded extra clause scans, marked resets, verification and final emission in O(P²(n+1)(w+1)⁵) actions for w=bitlength(b+2), with polynomial control in u+w for fixed bucket count. Every pre-release comparison is concurrent with the physical scout. No absolute work-origin test occurs.

## A190c · Residual dispatch and a rank consequence

Conditional theorem. Preallocate the preceding gate and independently the [E188b](../E/cycle188.md) and [Z184b](../Z/cycle184.md) gates, with their own conventions, resources and applicable prefix tests. All require the static wall gate. E188b and Z184b may be trained on different supplied sublists. Disable a missing lookup on its own service only. At the wall prefer the first passing gate in a fixed order. Take the **actual** remaining long listed entries, including only those missed by all gates, for PI-160's affine assumptions, banks and key construction. This remainder can be smaller than the complement of the training lists. No gates depend on the later choice of key options. A residual key loss on an already served positive or interference with another guard refutes this extension.

Indeed every admitted positive has a single funded solver, including on intersections. All remaining inputs see the unchanged scout history. A hard key must therefore lose on positives outside the three gates, since choices safe there would combine globally as in PI-160. In particular set p≥T in A190b. Each active lost success matches its residual anchor's emitted string of length ≤T and passes the wall gate. It must violate the run product bound. This is for the **specified common policy**, with no quantification over policies after seeing a given partner. Hard keys and the resistant class may depend on the policies. If the residual list is empty, PB gives a batch. Prebudget the largest service reserve, the fixed product of monitor state counts and every full marked 36-row compilation with shifted halts and widths. Only polynomial dependence on w enters the common cap. Offline preparation includes all supplied choices and listed histories. Bare PB gives an external argument. No verified selection of the policies is claimed.

In this residual version take any R* of D189b, any integer D≥0 and t as in A190a with

    k < 2^((D+1)t).

Even after discarding any ≤2g representatives, the **joint span** on residue columns of the remaining projected equation spaces from [PI-159](../../proofs/affine187.md) has dimension ≥g+D+1. Indeed for each C of ≤g columns the remaining representatives include one with δ_F(C)>D. Otherwise the discarded terms cost ≤2g and the rest sum to at most k·2^(−(D+1)t)<1, violating D189b. Each projected equation space consists of coefficient combinations supported inside A_F, embedded by the separating prime. Restricting to equations zero on C gives exactly its δ_F(C)-dimensional subspace. If the joint rank were r≤g+D, choose min(r,g) independent pivot columns of the joint span as C. The kernel of restriction then has dimension ≤D, impossible. This concerns the chosen systems only. It supplies no answer-rank lower bound for arbitrary satisfying assignments.

Compare [Gaspers et al., pp. 1–3](https://cgi.cse.unsw.edu.au/~sergeg/papers/GaspersMOSZ14.pdf) for heterogeneous strong backdoors. The reversible count here uses ordered positive occurrences and a specific native clock. One open step is a gate recognizing arbitrary distant duplicates of a large head without accepting an alias.

**Control.** Python 3 checks run counts on short occurrence walks including repeated visits and stays. Expected A190 88209.

```python
from itertools import product
cases=0
for n in range(1,6):
    for a in product(range(3),repeat=n):
        pref=[0]
        for i,x in enumerate(a): pref.append(pref[-1]+int(i==0 or x!=a[i-1]))
        # path of visits to the positive occurrences after deleting other events
        for moves in product((-1,0,1),repeat=5):
            i=0; count=1
            for step in moves:
                j=min(n-1,max(0,i+step))
                count+=step*int(a[i]!=a[j])
                i=j
                assert count==pref[i+1]
            cases+=1
print('A190',cases)
```
