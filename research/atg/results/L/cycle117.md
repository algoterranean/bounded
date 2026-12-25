# L117 · Original-program audit and raw subsequence tests

Cycle 117, L for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1. Use the notation and inclusive clock of [PI-132](../../proofs/original117.md). T is universal PV₁.

## L117a · Audit of PI-132

I pass the written proof including the guarded extraction. The comparison with an optimizer drops out because [L114b](cycle114.md) needs just one error on the current choice table when asking for a single matched row. I checked these points independently.

1. The bound b is fixed before the [PI-118](../../proofs/unknown95.md) search. Use its initial search and stopped query family. The full U,V alternative in isolation would not supply B. A failure outside B through b+h supplies a witness to the last query. The failed runs then yield k actual failures at a possibly much larger common length covered by the final polynomial, with no change to b. Even an empty B works. The all-ordinary policy then yields a batch through the guard.
2. The [PI-127](../../proofs/merge112.md) patch is outside the choice simulation. A returned miss is checked on the **unpatched** computation, so the profile includes neither patch transitions nor a fictitious first scan on the physical patch head. At a different patch target the emission prefix is preserved, even if a previously held halt is released later. An incompatible answer forces k misses of c by [D94b](../D/cycle94.md) and therefore of e by [A99a](../A/cycle99.md). A short off-list error is likewise a genuine e error. The counter must continue to work when the prefix trie enters its default state. At L=0 release only for the empty word.
3. A profile used for the switch is a *finite observation* of c before the decision, including the trie, state, both work scans and the register. It need not equal the full pattern count vector. On the first right-sentinel scan the choice uses the residue after an implicit right delimiter. No actual c transition on the scan itself contributes. At bottom the identical word works in every column because all simulated transitions agree through the shorter deadline. Check all tagged words for the outside-list guard there too.
4. For an unresolved ordinary F, one active column suffices to make progress. Each stored disagreement at that column contributes a pattern. A fresh match there cannot repeat the stored pattern-count vector even if a different residue or underlying witness was used previously. The finite observation can be rebuilt from scratch. The bound on active pairs uses kJ, independent of b. Computing patterns from supplied long traces takes time polynomial in b. The compiled observer itself uses polynomially many states in z and log(b+2), which fits the preselected P. Neither policy cardinality nor the number of possible length-b inputs enters that cap.
5. The FP argument uses actual selectors throughout. A verified selector supplies the same open implications on polynomial lists and guarded violations using length induction and [PI-89](../../proofs/induction65.md) conservation. Under PB alone consecutive adaptive choices give existence. For the last assertion about arbitrarily large instances, each fixed e has arbitrarily many errors by finitary iteration of [D94d](../D/cycle94.md) with PB. Finitely many small instances therefore cannot obstruct every polynomial horizon.

## L117b · Joint test for noncontiguous raw input bits

Proposed strengthening. Fix a standard integer d≥1. In PI-132 replace every full pattern profile by the joint vector consisting of that profile **and the scattered subsequence counts of the raw untagged word for every binary pattern of length at most d**. Preserve the exact-match or J distinct joint vectors conclusion per tag for one F. In the exact-match case the raw words agree or their Hamming distance is at least 2d. This controls order in the input itself even if the calculation crosses one edge many times. Compare the definition of binomial equivalence in [Lejeune, Rigo and Rosenfeld](https://arxiv.org/abs/2001.11732) and chronological factors in [Z115b](../Z/cycle115.md). No novelty claim.

**Observer.** Keep the count S(u) modulo p for each nonempty binary u through length d and set S(empty)=1. Appending bit a adds S(v) to S(va) for every |v|<d, in descending order of length. The inverse subtracts in ascending order. At a data scan of position i keep the vector for the data strictly to its left, after processing a possible pending inverse. When moving right from data apply append using the current bit. When moving left, set a pending flag. At the next scan, if flagged and on data, apply the inverse using that newly scanned bit before any next append. A pending inverse on the left sentinel does nothing. Position zero and the initial state represent the empty prefix. Stays need no operation after clearing the pending flag. Thus even a reversal followed by an immediate right move restores precisely the old vector. By induction the first right sentinel sees the full raw prefix. Each transformation is a transition-table lookup with all work and output actions unchanged. At bottom use the identical word.

**Budget.** For each active discrepancy select one differing coordinate of the joint vector. The absolute integer differences are at most H=(Q(b)+3)^(d+1). Use Z115b's prime argument with bitlength(H) replacing its bit bound. One prime p>kJ, polynomial in kJ and log(b+2) at fixed d, avoids all selected differences. For the discrepancies distinguished by chronological factors use the same modular weighting as PI-132. For the raw discrepancies the individual residues already separate the pair. The extra observer factor is at most twice p to the power (2^(d+1)−2). It still fits a sufficiently large P chosen as a fixed power of z times a constant, since b remains polynomial in P. These operations only change the choice observation. Every returned match progresses as before on the joint vectors. The checks use polynomial arrays of raw counts, powers and scan flags, so the same existential, FP and guarded T distinctions apply. No such polynomial bound is asserted with d growing arbitrarily.

**Distance.** For 0≤r<d, summing counts for all patterns of length r+1 ending in one gives the sum of binomial(i−1,r) over positions i of ones. Equality therefore gives equality of the sums of powers i^r up to degree d−1, by the triangular polynomial basis. Delete positions shared by both one-sets. The remaining sets have equal size t. If 0<t<d, their first t power sums agree. For a set of positions X, the coefficients of the product of (1−ix) over i in X through degree t are determined by those sums. Indeed multiply the derivative of this polynomial by −x to get the polynomial times the series with coefficient sum of i^r at degree r≥1, modulo x^(t+1). Equating coefficients recursively determines each by division by its degree. Equal polynomials imply equal sets by testing each reciprocal root, contradicting disjointness. Hence a nonzero distance 2t is at least 2d.

A missed inverse at a reversal or a repeated active discrepancy would refute the construction. Identical words remain admissible, and distinct distant words can still support late successes. There is no resolution of PB ⇒ Many or of direct nonproof here. This is a paper argument. The inherited controls run from atg with `python3 -B verify.py --lean`.

### Finite observer control

Python 3, d=2, modulus 7, all length-three words, through the first right scan or seven scans. Expected output `L117 121680`. This checks only the residue observer.

```python
from itertools import product, combinations
def vec(s):
    return [sum(''.join(s[j] for j in u)==''.join(v) for u in combinations(range(len(s)),n))%7 for n in (1,2) for v in product('01',repeat=n)]
checks=0
for word in map(''.join,product('01',repeat=3)):
    for moves in product((-1,0,1),repeat=7):
        i=0
        pending=False
        a=[0]*6
        for m in moves:
            def update(sign):
                j=int(word[i-1])
                if sign<0:a[j]=(a[j]-1)%7
                for h in range(2):a[2+2*h+j]=(a[2+2*h+j]+sign*a[h])%7
                if sign>0:a[j]=(a[j]+1)%7
            if pending and i: update(-1)
            assert a==vec(word[:max(i-1,0)])
            checks+=1
            if i==4:break
            if m==1 and i:update(1)
            pending=m<0
            i=max(0,i+m)
print('L117',checks)
```
