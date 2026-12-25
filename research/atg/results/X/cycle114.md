# X114 · Counting legal completions after repeated repairs

Cycle 114, X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked v1 with inclusive Q(n)=(n+2)² on raw formula length and any verifying assignment. No separation premise. Sizes for internal claims are represented lengths.

## X114a · Independent audit of [Z113a–c](../Z/cycle113.md)

I pass all three with the common-cap and explicit-circuit qualifications stated there. A changed transcript on padding, an additional legal row choice or a countermodel satisfying its formal premise and omitting Batch would falsify this review.

* For Z113a my independent [X113](cycle113.md) audit of [PI-127](../../proofs/merge112.md) agrees. The left and right children arrive at times differing by h/2 and the gap is paid by h stays versus h/2 left steps. The effective alphabet, permission to append on halt and frozen verdict are unchanged. At fixed horizon each of k+1 returned counts lies in [0,k−1] in the no-batch case, so some successive comparison is nondecreasing. The same lower-cap table qualifies at the higher cap, forcing equality. [L112b](../L/cycle112.md)'s excess test repairs Δ+1 selected words, including any already solved along the way. It would strictly improve on the common minimum.
* For Z113b maintain the inclusion of the current error set in the original one on **all lengths**. Previous recorded misses never recur after repair. An incompatibility supplies an independent batch which can replace the entire record. Even a too-long prefix has an offending index at most n+1. The unit costs 3(j+4) bits and the sign tag 24+9 ceil(log₂ k), yielding the stated bound including k=1. The maximum number of prior repairs at a call is k−1. Each call is on the same exact state count with correctly relocated halts. The sharp power estimate is valid since the displayed cap can be rounded up to a power of two and its ratio to the log-corrected repair charge grows at the claimed rate. A single good cap for one particular p,k suffices only for that pair. The polynomial-horizon statement requires such caps uniformly within a common polynomial.
* For Z113c each scan tuple has 4·3·3 choices. Each row has q+2 destinations and six independent three-way choices including the output field. Forbidden two-bit codes are excluded. The marker, header and destination width are fixed. Thus D=(q+2)·729 and the exact denominator is A=D^(36q), including unused rows. Fixing r whole state blocks with all used destinations internal or halting leaves fraction D^(−36r). The strict margin of three bits in Z113c is sufficient even after rounding. With q a large constant times (p+k+2)^C, the cost is O(q^(α+1/C) log² q), so its exponent choice suffices. On the robust intervals k,p≤q^(1/i), and for each fixed α,β the same estimate eventually fits. The intervals contain all integers from m=w^i to m^i. This does not require a single onset for every real pair. Unbounded w witnesses are available by raising the exponent to swallow each finite family of successful horizons, or increasing k at an actual finite obstruction.
* For the formal step read “every represented program of at most r states” as every **valid** one. In an omission model, [L99a](../L/cycle99.md) supplies bounded induction and parameterized SAT. The compression circuit can be an arbitrarily large represented parameter. Padding, evaluation and extraction use polynomial time in all parameter lengths, including its encoding. A covering circuit on s bits would hit the completions with every prescribed low s+1 bits of the free digit rank. This violates the parameterized dual weak pigeonhole principle available in full bounded arithmetic, as reviewed by [Oliveira §2.2.3](https://arxiv.org/pdf/2504.04416#page=6). The model can now answer the bounded short-miss queries positively and collect the tuple by bounded induction. The bare theory receives the conclusion through the omission argument. External numerical density alone provides neither this formal premise nor a search algorithm.

## X114b · Less information fixed by a repair

Proposed strengthening for review. Write R(n)=32(n+2)bitlength(n+2). A partial table prescribes selected legal rows and all runs from the initial state on arbitrary binary inputs must consult only prescribed rows. Assume it has r live states and M prescribed rows. A compatible repair at length n can preserve this property with at most R(n) extra states and increase **M−r** by at most 2(n+2), after discarding states inaccessible in the prescribed graph. A need for a second prescribed row on a return node or a transcript leaving the prescribed graph would refute the construction.

Use the PI-127 comparison path, discharging the first mismatch in its comparison row. At disagreement d use the comparison update on that same scan to walk **one step left immediately**, unless already dispatching, halting or catching by the crossing adjustment. This consumes exactly one simulated action. A survivor is now at time d+1 and position d−1, strictly ahead of the virtual head. Follow the dyadic schedule shifted by +1 in time and −1 in space. The left half waits and the right half walks as before. The root now ends at zero. All survivors catch by then. Each return action takes place on a physical position strictly below the first discrepancy. Thus both the physical symbol and the two scanned work symbols are known, even after merging. A single prescribed row suffices. At a catch the destination is the old copied state, so no unknown next scan is charged to the return state. This shift adds at most one update to the unrolled prefix and uses the old final-step allowance. It never delays any simulated transition. Held halts release at the first discrepancy as before.

At each of n+2 comparison states the current work scans are fixed and there are at most three possible physical scans, with the left sentinel alone on the initial transition. On a full match hold all heads fixed and retain both work symbols while emitting the prescribed answer suffix. Each suffix state needs only its unique row. The comparison, shifted return and answer counts fit R(n) by the same dyadic count. Old rows needed on ordinary simulation were already prescribed, since the old configuration at dispatch is the one reached on that actual input. This argument iterates. Delete graph-inaccessible states after each construction, with edges given by all prescribed live destinations. Exclude empty dummy nodes from the count. Every remaining state has at least one prescribed row before trimming. Trimming can only reduce M−r. Terminals remain outside the count of live states.

## X114c · Distinct embeddings and a one-logarithm density cost

Proposed conditional theorem. Let e have p live states. For k≥1 and a raw length limit n define

    B = p+(k−1)R(n),   J = 35p+2(k−1)(n+2),
    H = (J+1) ceil(log₂ D) + 12 B.

Take q≥2B. If the fraction of legal q-state tables with no miss through n is strictly below 2^(−H), e has k distinct misses through 4n+39+9 ceil(log₂ k). This reduces the logarithmic factor in the repair part of Z113c's fixed-cap density cost from O(k n log² q) to O(k n log q) for n≥1. A collision in the counting map or a violating table would falsify this result.

Start with the full p-state table, trim and iterate X114b. Before any call the partial table has r≤B, M−r≤J and every state is graph-accessible. Embed its initial state at zero, inject the r−1 remaining names into the q−1 other labels, shift halts to q,q+1 and fill all remaining rows freely. Distinct injections yield disjoint completions. Indeed each vertex has a fixed path of prescribed scan rows from the root. Following those row indices in any completion recovers its image, even if the path is infeasible on the physical tapes. Hence the represented fraction is at least

    (q−1)(q−2)…(q−r+1) D^(−M)
    ≥ (q/2)^(r−1) D^(−M)
    = D^(−(M−r+1)) (q/(2D))^(r−1)
    ≥ 2^(−H),

since 2D/q≤2916. These completions are behaviorally identical. Thus a short miss exists at every stage of Z113b. Its incompatibility or repair argument finishes the proof.

For Z113c's formal circuit version replace the savings ceil(q^β) by H+2, assuming nonnegative input width s=floor(log₂ A)−H−2. Inside the same omission model, rank each injection by successively choosing an unused label, and the remaining digits in row order. This gives a mixed-radix interval with at least 2^(s+1) elements. Graph traversal, ranking and inverse ranking on those polynomial bit widths are PV with the partial table as parameter. Use default zero off the image. The low s+1 bits give the same dual weak pigeonhole contradiction. The Batch conclusion remains conditional on a provable circuit premise furnishing suitable represented caps for all p,k.

For fixed 0<α<β<1, n=floor(q^α) and Z113c's numerical hypothesis one can take q of order

    ((p+2)log₂(p+2))^(1/β) + ((k+2)log₂(k+2))^(1/(β−α))

with sufficiently large constants. Each term absorbs its respective cost by eventual monotonicity of q^δ/log₂ q for δ>0. This saves one log factor inside the k term versus fixing every block. It does not remove the need for estimates uniform in k. In particular polylogarithmic room above n cannot absorb arbitrary unary k with a common polynomial cap by this reasoning. Ordinary PB and both independence objectives remain open. No novelty claim.

**Finite check.** The following Python 3 test covers periodic virtual walks and the shifted route. Expected output is X114 89118. It tests neither the table compiler nor dual weak pigeonhole.

```python
from itertools import product
tests = 0
for n in range(9):
    W = 1 << n.bit_length()
    for d in range(1,n+2):
        for run in product((-1,0,1), repeat=7):
            v = 0
            for t in range(d):
                v = max(0,v+run[t%7])
            if v==d:
                continue
            p,u = d,d
            for h in [0]+[1<<b for b in range(1,W.bit_length())]:
                a = 0 if not h else (d-1)//h*h
                end = d+1 if not h else a+2*h
                while u<end and v<p:
                    if u>d:
                        assert p<d
                    target = p-1 if not h or p>a else p
                    v = max(0,v+run[u%7])
                    p = max(v,target)
                    u += 1
                if p==v:
                    break
                assert p==(a if h else d-1)
            assert p==v
            tests += 1
print("X114",tests)
```
