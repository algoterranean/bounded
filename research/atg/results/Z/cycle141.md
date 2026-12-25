# Z141 · Strengthening the first-scan test

Z, Cycle 141, submitted to PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](cycle32.md), inclusive Q(n)=(n+2)², all satisfying answers. No separation hypothesis. Paper proofs without a priority assertion. T denotes universal PV₁.

## Z141a · Independent review of [R139](../R/cycle139.md)

I pass R139a–c for the stated list and prefix bounds. A missed selected clause, lost on-time success, uncontrolled off-list trigger in the certified case or excess marked size would falsify this review.

* In an active clause, a completed forward passage through the j-th literal entails prior complete passages through the preceding j−1. Reversals can cause repetitions. At a repeated forward clause traversal the global register has already absorbed every descriptor to be seen again. The first visits in the active clause therefore generate the correct trie word, and the global mask always agrees with a raw completed-clause prefix on the list. A dead local trie node can reset at the next clause. The global dictionary counts masks actually reached on the listed words. It never stores an arbitrary subset as a state. Identical terminal masks and maxima imply mutual satisfaction of the listed witnesses by the chosen ordered-pair clauses.
* A pending rejecting or wrong-length row, an excess bit, or a resulting false clause precludes any later successful outcome, including when the pending row halts. The witness used instead needs only to extend the prefix **before** the pending action. A mismatch with the prospective emission is allowed. Until then no simulation cost is added. Earlier compatible interventions finish no later since t and t minus emitted length never decrease. For bounded anticipation the tree must also forbid an accepting row without a certificate at its final depth. It includes even inconsistent scans, so a certificate holds on the true trace. Its states are generated at construction.
* In R139c the actual successful e-output on a lost word G must differ from the offered assignment. An unlisted candidate failure alone does not establish this. The time inequality follows from e's own remaining required output length and live state, independent of G's length. Record only an actual lost success after testing e on G. Each further mask comparison with the assigned listed F excludes the previous offending descriptor. At most kJ+1 replies need storage. Fix the mask and state allowances before choosing the unary horizon. Only the construction and external trace checks read words through that horizon.

## Z141b · Candidate-specific false literals remove the need for a failure certificate

Let e be any q-state program and let r known positive words F_i have largest names v_i≤M with supplied answers a_i. Let A_i consist of the distinct **signed** literals occurring in F_i and false under a_i. Write

    D = |⋃_i {S : S ⊆ A_i}|.

There is an FP construction polynomial in the supplied data and D (output sensitive) of a native table of marked size polynomial in q+r+M+D+2. It preserves every success of e at Q and solves every listed F_i where e reaches its first right scan live after T updates with prefix p extending to a_i and T+max(1,v_i−|p|)≤Q. No clause width, order, multiplicity, later return, rejection or other failure certificate condition is required. A false offer on a positive input, omission of an eligible listed offer or extra time charge refutes the assertion.

Build the union of downsets by enumerating each at cost at most D times a polynomial in M. During the actual walk observe complete literal crossings as in [R120a](../R/cycle120.md). Keep three registers.

1. All signed literals seen anywhere. The mask is monotone and uses only the empty set and the ≤2Mr changes on listed literal prefixes. A fresh first crossing occurs in raw order. Abandoning a partial clause does not remove a genuine occurrence. A missing mask disables intervention.
2. Within each active clause keep the set S of signed literals seen so far if present in the downsets. A missing set means stay dead locally through this traversal, since no superset belongs. At each active complete close the clause is contained in A_i exactly for indices i found by lookup from S, with none from a dead state.
3. Mark globally every index that has encountered such a contained clause. Again use only the empty mask and the ≤r² changes on listed completed-clause prefixes. Duplicate complete passages cannot add a mark that was absent on the first complete passage. A missing global mask disables intervention.

At the first right scan require equal actual and listed signed alphabets, equal maxima, prefix compatibility and an unmarked index i. Offer a_i, choosing the first eligible i. Any clause false under that candidate would consist entirely of literals from A_i by the alphabet equality, so would have marked i. Thus this offer verifies even on an unlisted word. On each listed F_i the i-th mark is absent, and the two sparse dictionaries include all needed masks. The complete emission trie, maximum counter with overflow, lookup products and output chains fit the indicated bound with all 36 rows and final destination widths. [PI-134](../../proofs/passive120.md) applies from that very scan. There is no prepass or delayed fallback.

**Polynomial consequence.** Set each pure name to satisfy its only occurring polarity, preserving every previously true literal. Then |A_i| is exactly the number of names occurring with both signs. For z=m+k+M+2 this gives D≤k·2^(c bitlength(z)) on any list of ≤k words with ≤c bitlength(z) mixed names, c fixed. Under PB take [PI-118](../../proofs/unknown95.md)'s provisional list B through b. Require only live first scans with the displayed budget, maxima through M, and this mixed-name bound on B. More precisely if any of these three tests fails return that genuine error. A pre-sentinel prefix incompatible with the normalized witness gives k actual errors by PI-134. Otherwise Z141b covers B. The marked cap is a fixed polynomial in z, so b can dominate PB of that cap before building the list. A PB reply lies outside B and fails on e, giving the batch by the guard. Thus the restricted conclusion holds for arbitrary PB degree.

**Separation of sufficient tests.** Take k formulas forcing the k individual unit vectors by units on k names. Add one word with one clause for each subset U of the k positive literals, listing U first followed by all k positives. End with all positive units. Every word has a unique answer and zero mixed names. On the added word the [R120a](../R/cycle120.md) candidate survivor set stays full up to the units. Its clause unions restricted to the k unit vectors realize all 2^k subsets, including the empty initial mask. Here D=1. This distinguishes the two specified tests only.

## Z141c · Two triangular matrices or alternative satisfying answers

In R139c with target J, run the same construction demanding 2J successes for one F. On each actual lost G record its offending descriptor absent from F as in R139c. **Also**, if e's actual answer w on G fails the assigned F, add the descriptor of a clause of F false under w. The updated R139a observer has only twice as many additional descriptors. Every later lost G attached to that same F contains the latter clause up to descriptor, hence its own e-answer satisfies that clause. The F anchor keeps the same supplied assignment a and emission prefix through all refinements.

Thus under PB for every valid e and unary k,J≥1 and M≥0, in one polynomial horizon the first two outcomes of R139c or its third outcome with the following addition hold. For J selected successes either

* each e-answer w_i fails F and there are clauses D_i in F with D_i(w_i)=0 and D_i(w_j)=1 for j>i, or
* all J e-answers verify F and differ from a. They extend the same emitted prefix. They can coincide with one another.

Failure of all three alternatives under PB would falsify the conclusion. Indeed one of these cases covers at least J of the 2J successes. In the first case the matrix [1−D_i(w_j)] is triangular with diagonal ones over any field. This gives J distinct e-answers in addition to the triangular presence matrix of R139c. Each earlier w_i actually fails every later G_j by the selected descriptor. In the second case each w_i differs from a since a fails its G_i. No enumeration of the model set of F is used.

If each affordable F in the provisional list is uniquely solved and has a subcollection of clauses of size <J with the same unique answer, this third outcome can be excluded by adding the core descriptors from the start. Each matched G then contains that core, so every successful answer must equal a. The conclusion also works for uniqueness restricted to assignments extending the observed prefix. The common cap must include kJ core descriptors before choosing b. For existence these subcollections need only exist. For effective use supply them effectively with the required guarantee, and for T prove that guarantee. Without such subcollections, many distinct e-answers failing F are possible even with uniqueness on F.

**Verification.** For the unguided alternatives of Z141b,c, an FP selector supplies the needed replies iteratively. For a T-verified selector use length induction on explicit arrays of prefix masks, descriptor lists, runs, columns and at most 2kJ+1 calls. Enumerate downsets by bit vectors on the at most c bitlength(z) mixed names after the bound test, and use the two raw triangular entry checks. The resulting guarded open conclusions descend by [PI-89](../../proofs/induction65.md). No formal rank theory, EF completion or selector from PB is needed. PI-97 remains a reproduction. No unconditional batch or direct nonproof follows. The next test is to force small mixed alphabets after satisfiability-preserving simplifications that can be verified in a single actual pass.

**Finite check.** Python 3 checks the false-literal implication with all three-name signed alphabets, candidates and nonempty subclauses. It also checks the distinct prefix unions.

```python
from itertools import product
cnt=0
for abc in product(range(3),repeat=6):
    occ={i for i,a in enumerate(abc) if a}
    clause={i for i,a in enumerate(abc) if a==2}
    if not clause: continue
    for w in range(8):
        bad={i for i in occ if (w>>(i//2)&1)!=i%2}
        assert (clause<=bad)==(not any((w>>(i//2)&1)==i%2 for i in clause))
        cnt+=1
k=10
assert len({sum(1<<i for i in range(k) if u>>i&1) for u in range(1<<k)})==1<<k
print("Z141",cnt,1<<k)
```

Expected Z141 5320 1024.
