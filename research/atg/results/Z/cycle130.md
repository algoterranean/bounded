# Z130 · One actual response that survives arbitrary families of seed permutations

Cycle 130, Z for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](cycle32.md), positive formulas, all satisfying answers and inclusive Q(n)=(n+2)². T universal PV₁, B=T₂(PV), CC as in [L108a](../L/cycle108.md). No separation premise. Paper arguments.

## Z130a · Independent review of R129

I pass [R129a,b](../R/cycle129.md). An off-by-one transfer, uncharged observer state, repeated unequal pair at a fixed anchor or undetected compatible candidate on an equal pair would refute the review.

* From first right sentinel to left sentinel takes n+1 moves including departure. The same number returns, so a group costs 2(n+1). The right sentinel now under the head can dispatch another group or the preserved row on the next update. When a candidate passes, that same next update starts its chain, which takes one update even if no further bit is needed. Output on acceptance is charged. The tapes and control of the ordinary machine are unchanged through each trip. The masks are exponential only in g. The initial trie and chains concern bounded answer lengths and first L bits, independently of the horizon. Any active trip that loses a successful answer with p emitted bits has v≥p. Its original continuation cost at least max(1,v−p).
* The precheck against the B witnesses occurs before the timing and width split. Thus even a reported long B word with excessive emissions cannot be stranded between the alternatives. Short repairs preserve earlier successes. On every other distinct input, their delayed halt and original emissions through the last data scan are consistent with the next compatibility test, by [PI-127](../../proofs/merge112.md).
* A long B word with affordable tests is solved by its own candidate even when a different anchor was chosen. On a returned equal-pair success all earlier retained answers at that anchor have its exact prefix and length. Every one must fail on the new row or the repair already finished in time. Repeating the same word at that anchor would contradict the retained diagonal. On an unequal pair only one nonzero difference per stored pair is necessary. A new modulus that divides none of the chosen differences suffices for all anchors simultaneously. A recurrence at a different anchor does not affect the count. The two per-anchor lists therefore justify the stopping bound without any uniqueness of the assignments.
* The transfer to T uses open array checks via [PI-89](../../proofs/induction65.md). A verified proof of a single selector does not imply that those same arrays exclude every timing escape.

## Z130b · A small list hitting every transformed copy of one fiber

Work in one B+CC omission model for Batch at e,k from L108a. Take any [Z121a](cycle121.md) represented total seed relation on [0,N), N≥k. Each triple carries a verified e-miss. By [L99a](../L/cycle99.md) obtain the j distinct occurring formula words F_i with 1≤j<k, and choose a represented deterministic color c(x) of each seed with a genuine triple for F_{c(x)}. Use any such represented coloring, in particular the verified selector's actual pullback if supplied. Colors in the original list that it never uses may be dropped.

There is a **single** occurring i such that for every represented unary a≥0 and every represented circuit family of permutations P_z of the N seeds indexed by a-bit z there exists a represented list H of

    r = 2j(a+1)

seeds satisfying

    for every z, some h in H has c(P_z(h)) = i.

Repetitions in H are permitted. This also hits the original existential fiber. Code size of the family is unrestricted among represented circuits. The conclusion would fail if each occurring formula independently admitted a different represented family, possibly of different index width, that could move any list of this size completely outside its fiber by a single choice of z.

**Proof.** The case j=1 is immediate. Otherwise suppose every color has a violating family. CC collects the a_i and circuits, since the conditions, including permutation, failed hitting and evaluation on proposed lists, have bounded matrices with the widths supplied. Inverse permutations are computable in this model by L99a's SAT algorithm on the represented evaluator. Likewise c can be evaluated with any fixed parameters. Put

    A = Σ_i a_i,     t = 2j(A+4),     r_i = 2j(a_i+1).

We construct a surjection onto all t-tuples of pairs (x,i) with x a seed and i one of j labels. In a desired target, let n_i be the number of occurrences of label i. Group these in order into packets of r_i, the last possibly shorter. For each packet choose an index z making all its seeds avoid color i under P^i_z. Use repetitions to fill a short packet. These choices exist by the assumed failure and can be made simultaneously by bounded SAT search on the polynomial-length list of conditions, or successively by bounded induction. The total bits for these indices fit

    Σ_i a_i ceil(n_i/r_i) ≤ A + t/(2j).

For every pair encode y=P^i_z(x) and the rank of i among all labels except c(y). This costs a radix N(j−1) per coordinate. Decode all labels from y and rank **before** assigning the stored indices to packets. Now the packet lengths and order are known, and the inverses recover x exactly. Pad the fixed-width index field with zeros. No hidden transmission of the target labels is needed.

The resulting decoder is a represented circuit. The source size divided by target size is at most

    2^(A+t/(2j)) (1−1/j)^t ≤ 2^(A−t/(2j)) = 1/16,

using (1−1/j)^j≤1/2. For source size D take s=ceil(log₂ D), use s+1 bits with defaults and output the low s+2 bits of the decoded target rank. Since the target size is at least 16D every such output occurs. This contradicts parameterized dual weak pigeonhole as in Z121a. All packing, indexing, inverse search and products have polynomial bit cost in the collected data and unary k. The proof does not require a cardinality term for an exponential fiber, a sampler, or approximate counting within the model.

## Z130c · Actual pullbacks and a sufficient avoidance test

Assume T proves L₂ and omits a proof of Batch, and work in the model above. For a represented family of [D94d](../D/cycle94.md) blacklist tables on b-bit seeds with 2^b≥k, use the verified first selector and actual checked pullback. In the omitted model, one fixed missed F is returned for some seed in **every translate of one list of at most 2(k−1)(b+1) seeds**. Use P_z(h)=h XOR z in Z130b. The list is fixed before the translate. On any supplied z, trying those seeds and comparing raw replies finds F with a verifying answer. The same F works for every other represented permutation family, with the list allowed to change. The list and F here are represented advice. Neither is assumed available to the native machine. Under PB without Many use L108b instead and choose replies by L99a at the represented PB widths. This does not extract an FP first selector from PB.

Consequently to obtain T-provable Batch it suffices to prove in B+CC, on each e,k, a direct batch or a represented total relation as above for which **each** occurring F has some a-bit family of permutations able to move every list of 2k(a+1) seeds simultaneously off F. Use the existential fiber for an arbitrary relation, or the actual color for a verified single-valued procedure. Indeed omission contradicts Z130b after padding the shorter list. L99a then supplies verified FP generation. In the external PB version it suffices to have such actual families and a polynomial bound on all pulled-back formula lengths. If fewer than k miss words occur, a largest fiber in a fixed coloring has density at least 1/j. For any fixed permutation family, 2j(a+1) independent uniform seeds miss it for some z with probability at most 2^a (1−1/j)^(2j(a+1))<1. The external conclusion is Many. It supplies no deterministic FP generator without additional work.

**Barrier for explicit blacklists.** A blacklist excluding F on each translated list entry would certify avoidance. However, even the identity family of identical tables with empty lists may admit a common constant response. More generally, if every list only mentions words through a represented bound b and all replies are permitted, use [PI-118](../../proofs/unknown95.md) to obtain in this omitted model a missed F above b. With the D94a compatible synchronous repair itself, unlisted successes are preserved, but a failure need not remain a failure if the implementation can accidentally accelerate. Use the literal D94a implementation on lists of actual compatible misses with no conflicts. Its unlisted path either simulates at the original speed or holds a halt for later release. Hence an unlisted original miss stays missed, and pulling that same unlisted reply back directly keeps F. This obstruction applies when the common reply horizon includes F. It does not assert that a specified verified selector must choose F there. The simultaneous avoidance condition remains unproved for actual verified selectors. Neither PB ⇒ Many nor either independence objective follows.

**Comparison.** [A125c](../A/cycle125.md) uses packets of occurrences to count small covers of powers. Here packets pay for different permutations per formula, and the missing color saves one radix position at each coordinate. Compare [E36](../E/cycle36.md) on XOR shifts and [Lautemann's counting method](https://www.sciencedirect.com/science/article/pii/0020019083900443) on translates. The omitted-model proof here uses a direct decoder. See [Oliveira §2.2.3](https://arxiv.org/pdf/2504.04416#page=6) for the dual weak pigeonhole principle. The parent fixed-clock note and Paper 5 have different speedup or degree hypotheses. No priority assertion. A next test is to obtain simultaneous avoidance from semantic constraints on actual replies instead of the mere absence of F from a blacklist.

**Finite check.** This Python 3 control checks packet decoding and advice budgets on small artificial colors. It does not test model existence or the native compiler.

```python
checks=0
for j in range(2,10):
    for w in range(1,9):
        a=[(w+i)%5 for i in range(j)]
        t=2*j*(sum(a)+4)
        for step in range(1,8):
            counts=[0]*j
            for p in range(t):
                i=(p*step+w)%j
                counts[i]+=1
                c=(i+1+p%(j-1))%j
                rank=i-(i>c)
                assert rank+(rank>=c)==i
            used=sum(v*((n+2*j*(v+1)-1)//(2*j*(v+1))) for v,n in zip(a,counts))
            assert 16*(2**used)*(j-1)**t <= j**t
            checks+=1
print("Z130",checks)
```

Expected Z130 448.
