# G108 · Catching up with a finite prefix at no clock cost

G, Cycle 108. Proposed proof for PI and E under the [contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Use all [v1](../Z/cycle32.md) rows, any answer, Q(n)=(n+2)² inclusive. No complexity separation. Compare [D94](../D/cycle94.md), [A99](../A/cycle99.md), [D101](../D/cycle101.md), [G102](cycle102.md) and [E104](../E/cycle104.md).

## G108a · Transfer with three explicit escape conditions

Fix rational α>0 and a sufficiently large effective integer C depending on α. Given any valid e and positive unary k put P=C(1+ceil(log₂ k)), H=3P and L=4H. From PB at Q one obtains within one polynomial horizon in marked size plus k either k distinct genuine Q-errors of e or one of these witnesses on an actual positive word Y of length at least H.

1. A genuine e miss whose first P tokens have fewer than αP complete literal occurrences.
2. A successful e run with one work head first reaching zero-based cell L before H+1+L logical updates have been performed.
3. A successful e run whose input head returns to the first H data bits after reaching position H+1.

FP generation follows from an FP refuter. A T-verified refuter gives a T-verified alternative, for T universal PV₁. Thus the corresponding unrestricted batch conclusions hold on tables for which these escapes are ruled out at the parameters in question. Both work heads may travel arbitrarily far after the initial condition, and arbitrary reversals confined to the input tail are allowed. A violating table and replies, a lost last update or an excessive compiler size would refute this result. The restrictions have not been established for arbitrary tables.

**Prefix coding.** Among P tokens delete duplicate complete literals inside each clause including the possibly incomplete last clause, then delete duplicate complete clauses. Keep first copies. This preserves the parser state at the cut, maximum, and every answer in every valid continuation. The retained number of complete literals is o(P) uniformly. Indeed only finitely many distinct complete clauses have length below any fixed B, so the number of clauses left is at most a constant depending on B plus P/B+1. Within each there are at most 2A short literals of name ≤A. All longer literals together number at most P/A. Choose A, then B large compared with A, then P large. Thus on the dense branch at least αP/2 complete literals are deleted. Choose C large enough to free at least 24+3 ceil(log₂ k) tokens. Prepend a clause with both signs of one followed by the fixed-width copy index in signs on one. With at least 16 residual tokens choose zero through two extra complete 8-token tautologies on one to match the residue modulo three, then fill with three-token literals on one inside the first clause after the index. Thus the maximum is unchanged on nonempty positives. Sparse prefixes are unchanged. Dense images for different indices are disjoint by their prescribed first signs.

**Exact synchronization.** Make k tables. Scan H data bits to update H+1 with work heads parked and no emissions. Shorter positives are solved by an exhaustive trie within Q including the empty case. At update H+1 load into control the precomputed configuration of e after H+1 updates on the recoded prefix. No later bit has yet been seen. Freeze any halt. From the next update run one logical transition per update, including the final one. Hold the physical input at position H+1 until the virtual head reaches that position, using the stored recoding for earlier scans. Then follow directly. Any later disagreement requires escape 3, detected in the external run rather than by an invisible left marker.

For each work head keep cells 0 through L−1 in control until first reaching cell L. Let v be the logical position and p the physical position, initially after startup p=0≤v. All cells strictly below p are current physically. If the new virtual position is v′, choose p′=min(v′,p+1). This takes a legal single move since v′≥p−1. If advancing, write the new content of p from the stored cells on that update. No other committed cell changes. At first reaching L, p=L unless escape 2 occurred. Indeed once p=v it follows forever while virtual, and until equality it advances at every step. At equality on first reaching L the whole physical tape is correct including the untouched blank tail. Discard that head's bookkeeping permanently. Reject if the first arrival has p<L. This procedure uses neither hidden wall tests nor a change to either alphabet.

Drain pending bits in order, enqueuing the current bit before sending one if possible. Release any halt as soon as empty. On a successful path with ≤H emissions through update 2H+1, the queue empties by then and remains empty at each update end, so even a last-update emission and halt are preserved. A held early halt with ≤H bits completes in time since n≥H. The queue never needs more than H+2 slots.

**Early emissions and extraction.** Pull back any supplied miss by forming Y and retaining the supplied assignment. If e succeeds there, check the two motion escapes. In the remaining case the early output has more than H bits, hence n≥2H by unary cost. Keep just the first 2H bits of Y. If inside a clause, complete a partial literal with at most one further stroke and a delimiter as needed, add both signs of one and close. Completed clauses retain their witnesses, and the new maximum is at most 2H/3+1≤H. Append one through k copies of the tautology on one. Resize the old witness. These k distinct words share all scans through update 2H+1 with Y, forcing excessive output and genuine failures. If e instead misses Y then a sparse prefix gives escape 1. Otherwise one dense error per index gives k distinct words.

The state count is polynomial in the original state count times 2^O(H) times a polynomial in H. The work prefixes, virtual input, output queue and head positions all fit this bound. At startup the precomputed configuration uses only one e state, computed by H+1 explicit transitions. Fill the 36 rows and renumber halts. Full scans, precomputation, trie synthesis, all k queries, trace comparisons and witness construction cost polynomial in original input lengths and supplied replies. PB bounds each reply at a fixed power of the new table size. The internal claim uses length induction on the explicit scans, the inequalities for p and the queue, and the finitely bounded short-name and short-clause counts. Equivalently the compiler can check release lengths directly and use the finite pigeonhole bound above by sorting retained entries. The guarded conclusions descend by [PI-89](../../proofs/induction65.md). No formal machine verification is claimed.

## G108b · Limit of the prefix method

For arbitrarily large H divisible by three take the open clause, positive sign and only strokes through H. A representation that preserves every continuation, the parser state and all satisfying assignments with their exact lengths must fix this prefix. End the name immediately and close the clause. The maximum name must be H/3−2, exhausting the entire available stroke budget. Only one literal fits. Its sign must remain positive. This refutes disjoint recoding of every prefix under these conditions. The obstruction concerns one specified prefix length and permits a different strategy on long runs.

Compare [Biere and Heule, p. 3](https://www.cs.cmu.edu/~mheule/publications/pos18.pdf#page=3) on CNF permutations and the parent fixed-clock speedup note §6 on padding. Unlike the prior permutation family in [G99](cycle99.md), the recoded part is accessible on the actual table under explicit escape tests. No novelty claim. Next test a longer scan with compressed storage for sparse prefixes and charging physical work movement before their classification.

### Reproduction

Python 3. The control tests clipping at the work origin and arbitrary first arrivals for the work commitment invariant at small cutoffs. It does not certify the transfer.

```python
from itertools import product
count=0
for v0 in range(4):
    for moves in product((-1,0,1),repeat=8):
        p,v=0,v0
        for i,a in enumerate(moves,1):
            u=max(0,v+a)
            q=min(u,p+1)
            assert abs(q-p)<=1 and q==min(i,u)
            p,v=q,u
            if v==5:
                assert p==5 or i<5
                break
        count+=1
print("G108",count)
```

Expected G108 26244.
