# R120 · A finite observer for many candidate answers at the first right sentinel

Cycle 120, R for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Exact full marked [v1](../Z/cycle32.md), T universal PV₁, inclusive Q(n)=(n+2)², any verifying answer. No separation premise. Mathematical submissions.

## R120a · Success-preserving simultaneous validation

Take an arbitrary valid q-state table c, a list B of k or fewer known positive words, and r≥1 supplied binary answers of lengths ≤M (unary M). Zero-extend each to M. At a word with largest name m≤M its first m bits are the candidate. This includes m=0. For a literal l let A(l) be the subset of candidates satisfying l.

Compute two finite dictionaries **on B**, omitting words with larger names. Start each word with P₀ the set of all r rows. Its successive surviving sets P are obtained by intersecting with the union of A(l) across each completed clause. Dictionary S consists of all these P including the initial set. At each clause let P₀ now denote the survivors immediately before that clause. Dictionary W consists of the empty set and all

    P₀ ∩ ( A(l₁) ∪ ... ∪ A(lⱼ) )

for the actual literal prefixes of that clause. Write H=|W|. There are at most 1+kr sets in S by monotonicity.

One polynomial-time compiler makes a table preserving **every success** of c by its original deadline. It additionally solves every listed F satisfying:

* m≤M and c first scans the right sentinel with t completed transitions, t<Q(|F|).
* Its b bits emitted before this transition form a prefix of some satisfying candidate of length m, and t+max(1,m−b)≤Q(|F|).

The state count is polynomial in q+k+r+M+H+2, independent of the listed word lengths. Construction time also charges their lengths. In particular with bounded clause width d on the listed words, H≤1+(1+kr)Σ₁≤ⱼ≤d(2M)^j. There is **no logarithmic limit on r** here. A false positive on a satisfiable input, missed listed guarantee, delayed old success or excess state growth would refute the result.

**Observation without a scan surcharge.** Follow c, including its work actions and emissions, until first scanning the right sentinel or halting. Maintain the following observers only on this part. On abandoning the observers just continue c. Only well-formed inputs need the invariant. The physical head path between the sentinels describes a nearest-neighbor walk among blocks of three bits. Track position modulo three from the left sentinel, correcting any left stall. A complete passage through a block from one side to the other reports its token and direction. An entry and exit on the same side reports nothing. Keep its three scanned bits, entry side and offset while inside. Thus the reported passages form a walk on the token boundaries. Matched exit and entry across an inter-block edge are simultaneous. Return to the left wall resets only the block parser. Stays charge one ordinary physical action and no extra report. At the first right sentinel all required passages are already known, including a last token recorded upon its exit.

Interpret forward open and close clause tokens on this walk. A forward open starts a fresh empty clause accumulator. Backward open discards it. A forward close with active accumulator intersects P with that accumulator and then deactivates. A backward close leaves the observer inactive for this clause. It was already processed. No forward crossing of an entire clause can be skipped: between the last forward crossing of its open and the first forward crossing of its close no boundary of that clause was recrossed outwards.

Inside an active clause use the same rule for a literal. Forward sign starts a signed literal, backward sign discards, forward terminator with active sign records it, backward terminator leaves that literal inactive. Count unary strokes by signed crossings after the forward sign, so retracing never double counts. Disable on overflow of M. Each completed forward literal contributes its A(l) by union, restricted to current P. Record the maximum completed index too. A repeated literal crossing changes no set already containing its contribution. At any point of an active clause the observed complete literals are exactly a prefix, possibly extending beyond the current position due to backtracking. Every literal of every clause has been counted by the first right sentinel. Hence the maximum is correct and the completed clause intersections are exact.

**Sparse dictionary implementation.** Allow P only in S. At that P allow clause accumulators only of form P∩W′ for W′ in W. At a missing lookup disable. Every completed forward clause before the first sentinel is either a new clause in increasing order or a revisit of a previous one. Revisits leave P unchanged. During an active clause on a listed input the current P is therefore contained in the original P₀, even on a later traversal after arbitrary reversals. For its observed prefix union U we have P∩U=P∩(P₀∩U), as required. Backtracking out of a clause discards that partial accumulator without intersecting. All these equalities are about actual masks, so duplicate representations can use the first index.

Track the emitted prefix separately with a trie on the r zero-extended candidates. An absent edge disables intervention. When the first sentinel is scanned, use the intersection of P and the current output-compatible rows, requiring b≤m. On success emit the remaining bits and accept on the final bit, starting on the present transition. With no remaining bit just accept now. If c would itself have succeeded, its remaining updates were at least max(1,m−b), even for emission on halt. Thus every intervention preserves success on positive inputs, including those outside B. A branch without intervention takes the prescribed transition of c immediately. Earlier halts also remain unchanged.

There are ≤|S|H accumulator pairs, ≤2+r(M+1) output states and polynomially many offsets and counters, with the logical state of c. Candidate bit output chains need at most polynomially many rows in r+M. All 36 scan choices per state and the exact marked destination widths are charged. Precompute mask operations, first successful row choices and shifted halts outside the running machine in polynomial time. No tape storage or uncharged query is used. For T, verify the passage records along supplied traces by prefix induction on their explicit arrays, with the maximum reached completed clause and literal indices as ghost variables. Mask equations use bounded loops over the rows. Apply [PI-89](../../proofs/induction65.md) conservation. This is a paper verification.

**Geometric sufficient condition.** In the incidence graph between the 2M signed literals and the r candidate rows, let d be any bound on the size of an induced matching. Every union U is generated by at most d literals. Indeed take a minimal subcollection. Each selected literal has a private candidate outside the neighborhoods of all others, giving the matching. Thus the same bound on H as for clause width d applies even to arbitrarily long clauses. One may compute H directly without finding such a matching. Compare the neighborhood-union convention of [Bui-Xuan, Telle and Vatshelle, abstract](https://www.sciencedirect.com/science/article/pii/S030439751100418X). The argument here counts only the actual restricted masks on B. This invariant measures the supplied witnesses and their chosen ordering, not an intrinsic lower bound on SAT.

## R120b · Force a missed word escaping the observer

In [PI-132](../../proofs/original117.md) prescribe additional unary M,H₀. Use c as there. On the provisional list B take as candidates the supplied witnesses of the words with largest name ≤M, padded as above, and include the all-zero row. Compute H on those words. If H≤H₀, either obtain the k-batch or require that the resulting **ordinary** F longer than L has at least one of the following properties:

* its maximum name exceeds M,
* it does not reach the first sentinel by its deadline,
* it reaches that scan with t prior updates and b emissions, but t+max(1,m−b)>Q(|F|).

When H>H₀ one may invoke this same result on a preselected subset of the B words with that dictionary budget, including only those candidate witnesses, allowing the ordinary F also to fall outside that subset. For instance take all listed bounded-name words of width ≤d for fixed d and set H₀ to the explicit polynomial above with r=k+1. Then the extra escape is having a clause of width >d. The alternatives preserve all tagged partners and matching claims. A returned ordinary miss with none of its allowed escapes or a circular choice of horizon would falsify this conclusion.

**Proof.** Increase the marked cap *before* choosing the horizon by the R120a polynomial factor with H₀ in place of H. Keep its observer alongside the unpatched c before first sentinel. On long inputs apply the intervention only when the choice is ordinary. Tagged continuations remain as in PI-132. The extra observer need not be part of the bins, since the decision to intervene is fixed for the ordinary mode independently of the chosen policy. A returned ordinary miss is a genuine c miss by preservation. If it belongs to the eligible B list and has reached the sentinel, compare the emitted prefix with its supplied witness. A conflict yields k actual e misses by [D94b](../D/cycle94.md) on c with the conflicting unit repeated one through k times. The **entire** pre-sentinel history is unchanged on extensions even when its duration exceeds |F|+1. A halting output too long uses the next name. Otherwise the intervention would have solved it given enough remaining updates. The bottom case needs no intervention.

PB gives existence, an FP selector gives generation, a T-verified one gives the guarded proof via the R120a invariant and PI-132. Use only the stopped query family of [PI-118](../../proofs/unknown95.md). No claim derives unrestricted Many or either nonproof. The next test is to recover enough time for the remaining output when the sentinel is late, since even one fixed assignment can expose that barrier.

**Prior work.** Compare D94a's exact dictionary and [Z117b](../Z/cycle117.md)'s prefix and last-block tries. Here the changed quantity is the surviving set of proposed answers, so the same finite states can serve words much longer than their own state count. Compare the fixed-clock speedup note §6 in the parent repository for different padding quantifiers. No priority assertion.

**Control.** Run this Python 3 fence with assertions. Expected R120 253125. It checks narrowed prefix-mask recovery on two clauses over every sequence of four nonempty neighborhood sets on four rows. It does not test the native compiler.

```python
from itertools import product
count=0
rows=15
for steps in product(range(1,16),repeat=4):
    p=rows
    history=[p]
    W={0}
    for a,b in (steps[:2],steps[2:]):
        W.update((p&a,p&(a|b)))
        p&=a|b
        history.append(p)
    for j,q in enumerate(history):
        for i in range(min(j+1,2)):
            a,b=steps[2*i:2*i+2]
            assert q&history[i]==q
            for u in (0,a,a|b):
                assert q&u in {q&w for w in W}
            if j>i:
                assert q&(a|b)==q
            count+=1
print("R120",count)
```
