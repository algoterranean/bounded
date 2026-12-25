# X230 · Joint proof search and the price of many prefixes

Cycle 230, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim template](../../baseline/Track_A/CLAIM_TEMPLATE.md). T is universal PV₁. Dec asks for a satisfying valuation or EF refutation. All gates use explicit lengths and fixed syntax. Use the complete marked native v1 table, all 36 rows per state, hidden tape origins, arbitrary positive challenges and any satisfying answer through the last inclusive update of (n+2)². All extra algorithms are external. No priority claim.

## X230a · [Z227a,b](../Z/cycle227.md) pass

Assume T+¬Dec proves H, with H the first or batch assertion throughout, and also P ≠ NP for part b. A malformed verification, uncontrolled exponent or unhandled hard-seed transcript under the gates specified there would refute this assessment.

* [L104b](../L/cycle104.md) supplies a verified disjunction on each explicit search. For an inner incumbent length b, order encodings by actual bit length first, then proof bits with zero padding. Every successful replacement freezes the corresponding zero. An earlier supplied proof at termination would satisfy a skipped zero query at the first unequal position, contradicting a retained checked EF exclusion, unless the original tuple already exited. Public records only need to rule out an earlier **accepted** proof by a checked exclusion on that fixed gate. No semantic optimality decision enters their open verifier.
* Inner calls, including replay, are polynomial in n since n dominates the original input. If the simultaneous bad-output gate has a valuation returned by the verified procedure, its circuit evaluation matches the unrolled program. A non-tuple run passes the open test. Thus the supplied bad output gives the original tuple. The bad-output exclusion and circuit alone fix a bound n^c on the initial pair. Outer minimization keeps this public predicate and cap unchanged and only needs a separate polynomial bound on its own gates and final exclusion. Ordered shortlex on self-delimiting pairs gives the same accepted pair on any two public exits at the same n. The circuits have no recursive calls to the outer routine. [PI-89](../../proofs/induction65.md) applies to explicit array checks by length induction and open conservation.
* For [D69b](../D/cycle69.md), at fixed stage i, polynomially many admissible lengths from s³ through s^(3i) and hints through i floor(log₂ n) bits cost a fixed polynomial in s. If all sufficiently large positive sources were solved on any one padding by that finite search, verification would decide SAT. Therefore one common hard source exists at arbitrarily large s for each stage. The selected admissible padded words defeat every fixed clock and every fixed logarithmic hint budget eventually on that union. A fixed dialogue and its first public exit give exactly such an algorithm on the seed. Computing the pair, evaluating it on the converted formula and projecting are polynomial even when the query size exceeds n by a fixed power. Any selected hint can be exhausted with this fixed clock. No common exponent over all possible dialogues, global selector or witness for the hard seed is implied.

## X230b · [L226a–c](../L/cycle226.md) pass

A failed guarded conversion, use of partial collection, or a split relying on incompatible assignments being realized together would invalidate this assessment.

* Each level's query for a short EF proof is an ordinary polynomially checked search. Only **successful** such queries delete nodes. A purported satisfying assignment survives all levels by supplied-valuation soundness. At the final level evaluating complete assignments suffices. For n=0 the direct evaluation decides the question. The [L92a](../L/cycle92.md) guarded writer therefore applies to the exhausted case.
* If no k-list of unrefuted gates exists, every padded candidate list either fails a syntactic check or contains a refutable gate. There is no need to test whether any gate is unrefuted in the relation. A supplied index and proof suffice. [L108a](../L/cycle108.md) bounds the selected outputs simultaneously over that **total** bounded-domain relation. This gives one B and contradicts the guarded conversion. [Oliveira, Lemma 5.9](https://arxiv.org/pdf/2504.04416#page=21) gives each individual extension. Taking the hull of all old parameters and a new bounded-length witness makes the extension cofinal.
* For standard k and t, k^d initial classes at d=ceil(log₂ t) allow d mergers, each retaining one product per group of k, with disjoint assignment fields. If no group gives the first alternative, a surviving unrefuted product gives 2^d different solutions in one extension. The labels are old, the assignments new. An old uniqueness proof instead gives the explicit separate-field incompatibilities even at represented k. No nonstandard number of unbounded EF choices is licensed in the merger argument.

## X230c · Every proof budget supports many distinct shortest refutations

Proposed extension of L226a. Fix unary B≥0 and k≥1, a valid e and an explicit F on n assignment positions. In polynomial time with T-verified open guarantees, return a solution or an EF exclusion of F, a genuine e miss, or **k distinct equal-depth restrictions F[p] with actual EF exclusions**. Each proof has length in

    (B, (2+|F|+B)^c]

for a fixed standard c independent of e and k. From any supplied earlier checked exclusion of one of these restrictions in shortlex order, produce a genuine e miss. Failure on even one valid input or an unpaid proof-length dependence would disprove the result.

In particular in every T-model with a perfect e, every undecided F has k such restrictions with their **shortlex-minimum** exclusions simultaneously coded, at every represented B and k. This requires neither CC nor an extension of the model. These final restrictions are refutable. They are different objects from the undecided gates of L226b.

**Proof.** Use L226a with demand k(n+1). Unless it finishes, keep its same-depth prefixes and records. Below each, repeatedly query e for checked EF exclusions through B of the two children, retaining the failed query of whichever child is followed. If either fails, follow one failed child. If both succeed, stop at the parent. A supplied solution of that parent would satisfy one of its two children, contradicting the corresponding proof. By the L92a guarded writer, the two checked proofs give a checked parent exclusion of length polynomial in |F|+B+2. The guard uses only F, the prefix and those two proofs. It has **no** inputs e,k or traversal history. At a leaf, direct evaluation gives a solution or a checked exclusion under the analogous short guard.

In either stopping case the current prefix still has its own retained failure against proofs through B, from the starting list or its most recent incoming edge. If the newly produced proof has length at most B, the retained failure gives a genuine e miss. Return that miss immediately. Otherwise minimize the proof over checked exclusions strictly longer than B up to its current length. Use e on SAT queries for the skipped zero tests of [PI-168](../../proofs/descent220.md), retaining failures. A supplied earlier exclusion of length above B triggers its first differing bit record. An exclusion through B triggers the original retained failure. Both supply the valuations on which e actually failed.

Descents from distinct initial prefixes remain disjoint. Among k(n+1) terminal nodes at depths 0 through n, at least k share a depth. A bounded scan finds the group. Each of the k(n+1) paths has at most n edges. Every upper proof uses the same two bounded inputs or one leaf evaluation. The shortlex phase uses only freshly rebuilt polynomial gates for single-proof checks and the current prefix. All runtime, storage and conversion costs are polynomial in the explicit inputs including B and k. Length induction on the arrays and [PI-89](../../proofs/induction65.md) conserve the open disjunction. There is no global reflection axiom.

**Consequence.** A local upper bound on the EF proof lengths of all refutable prefix restrictions of this one F would already prevent the simultaneous perfection and undecidedness. The same holds for a bound with fewer than k exceptional prefixes per depth. A construction seeking omission with ¬Dec must allow these intermediate proof costs at *every* represented scale, even for one fixed F. This does not force omissions from P ≠ NP. The parent work in `doc/plan/tensor_pv1/604_LAST_ZERO.md`, §609 and §611 concerns extraction, incompatible labels and first-position intervals under other hypotheses. §608 already treats simultaneous amalgamation for finite maximal families. Here only e, actual guarded exclusions and a polynomial frontier are used.

**Control.** The following checks the stopping rule on all 16,384 answer patterns below a three-level failed root. It does not verify the proof writer or model argument. Also run `python3 -B verify.py --lean` in atg.

```python
from itertools import product
count=0
# 3-level binary tree, leaf price always finite
for flags in product((False, True), repeat=14):
    small=[False]+list(flags)
    i=0
    while 2*i+2<len(small):
        a,b=2*i+1,2*i+2
        if small[a] and small[b]:
            break
        i=a if not small[a] else b
    assert not small[i]
    assert 2*i+2>=len(small) or (small[2*i+1] and small[2*i+2])
    count+=1
print("X230",count)
```
