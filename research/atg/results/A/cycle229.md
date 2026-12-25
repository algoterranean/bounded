# A229 · What an actual incumbent must do at entry to a region

Cycle 229, A for PI and independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [claim fields](../../baseline/Track_A/CLAIM_TEMPLATE.md). Original [v1](../Z/cycle32.md), all 36 rows per live state, two ternary work tapes with hidden origins, all positive words, any satisfying answer through the final inclusive square update. External algorithm and paper proofs. No claim of priority.

## A229a · [D228a,b](../D/cycle228.md) pass, and its family has a cheaper competitor

The NP and counting claims pass under their stated checkable promises. Conditional on the template, the gate accepts into the distinguished row exactly on the all-zero vector and on data (1,x,0) with X(x) true. The hidden head position records the number of failed clauses, not a scanned signal. The single write and left move followed by one read is valid even at the hidden origin. Every earlier row sees only the four clause bits and at most one extra bit, since both tapes still read blank. Fixing such bits leaves an unused dummy available to force failure of H. The number of completions of that pattern is at least 2^(t−6). The polynomial state envelope therefore pays for r(M) test words per pattern before trimming states. With 2C≤n+1 the time is at most n+1+(n+1)²+2≤Q(n). For raw-word counting, success supplies deterministic positivity. Without success, positivity must be certified separately, as D228 acknowledges. A missed row, a free bit duplicating the distinguished zero input, or an incorrect clock would refute this audit.

The resulting v cannot survive the **actual** [PI-170](../../proofs/activity224.md) comparison at demand one without yielding an original e miss. Use the one-live-state w emitting 1 and accepting immediately on every scan. It solves every v success, so there can be no separating v success. Even after an arbitrary wrapper adds other successes, if a noninitial terminal state has the same accepting emission 1 on every row used by successful runs, delete it and redirect all incoming transitions to emit a common remaining answer whenever the complete output from the incoming transition onward is that one bit. This last condition holds in D228 because the incoming probe is silent. It is needed for the one-bit shortcut. The unrestricted statement for arbitrary wrappers without this condition is not asserted. The unconditional D228 result concerns the supplied family, not all designated activation predicates. The [Z227b](../Z/cycle227.md) hard-seed dialogue can still avoid the hidden predicate on this family by a checked empty-word answer.

## A229b · Simultaneous tests against every fixed short continuation

**Claim.** Use the demand-one diagnostic of PI-170 with valid input e and common unary bound b or monotone local bounds B(w) as in [X225](../X/cycle225.md). If it returns incumbent v with q live states, supply **any** nonempty set S of s noninitial states. Let

    l = floor(log₂(9s−7)).

There is a deterministic polynomial procedure giving either a genuine witnessed e error or a single incoming transition row j from outside S and at most 2^(l+1)−1 distinct words solved by both v and e, of lengths through B(v) (or b). Each v run makes its first entry into S via j. Take the output prefix strictly **before** j, at whatever update j was taken. There is **no** fixed binary string of length at most l, including the empty string, that appended to those individual prefixes gives verifying answers on all the words. This includes alternative satisfying answers. Failure of the procedure on any checked S, including an unsound list or a false error, refutes the claim. There is no assumption that the row lists of X225 are unsaturated.

**Proof.** Assign to each incoming row an independent choice of such a string. Construct w deleting all S and replacing each incoming transition as follows. Emit the first bit and accept for a one-bit choice, or accept silently for an empty choice. For longer choices emit the first bit, write one trit on each work tape, stay on all heads and enter a new state. Encode each possible nonempty remaining suffix of length below l by a different triple of a new state and the two trits just written. There are 2^l−2 such suffixes. At most ceil((2^l−2)/9)≤s−1 states suffice. Each triple has the same action on all four input symbols. Emit the next bit and accept on the last, or write the next code and continue with stationary heads. Unused rows are legal rejects. Preserve all other transitions, renumbering live and halting destinations. The reduced state count makes w earlier irrespective of the other rank fields. All marked widths are recomputed.

Until first entry the two traces agree, except that the entering transition itself has been replaced. A v success avoiding S is unchanged. On a first entry at update t, let P be the prefix emitted before t. If P followed by the choice z verifies, then its length equals the length of v's actual successful output. Thus |z|≤Q−t+1, since v emits at most once per update. Also 1≤Q−t+1. Exactly max(1,|z|) updates are used from t through acceptance, without any extra scan. All tape contents can be overwritten at t because the continuation halts without consulting the old computation. This needs no position signal, restoration, preprocessing, changed alphabet, or slack.

Start with every string available per incoming row and choose one available string at each. Run the PI-170 comparison with w. Unless finished, the separating v success missed by w had to enter S. Also check e on it and finish if e fails. Delete **all** strings at the entering row for which that word's P followed by the string fails verification. The chosen string is among those deleted by the timing argument. Record the test. A repeated word at that row cannot delete a second time. Continue until an e miss is found or some list empties, and keep the tests for that row alone. There are at most 36q(2^(l+1)−1) comparisons. Every w is built from v, with no nesting or increase in the local bound. For a polynomial family of supplied regions one may repeat using the same incumbent and records. There is no simultaneous enumeration of all subsets.

The records are short and independently checkable. An equivalent consequence is that one test requires more than l further bits, or the shorter residual requirements at a single entering row have empty intersection. If they all require the same length d≤l, each residual predicate can be evaluated exactly on all 2^d strings. A list of contradictions involving only the originally printed answers would not suffice. This statement uses the simultaneous earlier-competitor procedure, not a postulated semantic minimum of v. For T verification the exhaustive deletion and trace arrays have polynomial lengths since 2^l≤9s. Use the same length inductions and open checks as [PI-168](../../proofs/descent220.md) and [PI-89](../../proofs/induction65.md).

**Reach and limit.** This obtains actual successful test families against exponentially many different assignments of tails to rows, with no increased local demand as in [A224b](cycle224.md). Compare the earlier tail repairs of [D180](../D/cycle180.md), which use additional input structure. Here a fixed continuation independent of future reads is the competitor. A computation that uses even a tiny extra input observation can branch. The tests do not prove that such a computation needs s states or is slow. Next test whether a shared bounded branching program can replace the region under the same first-error comparison. No selector for the remaining cases or independence conclusion is claimed.

**Control.** Python 3 replayed D228's 4,096 cases. This additional check exercises packing and the tail decoder only. Expected `A229 30544`.

```python
from itertools import product
count=0
for s in range(1,69):
    ell=(9*s-7).bit_length()-1
    enc={}; dec={}
    for j in range(1,ell):
        for suffix in product(range(2),repeat=j):
            i=len(enc)
            a=(i//9,(i//3)%3,i%3)
            enc[suffix]=a; dec[a]=suffix
            assert a[0]<s-1
    for j in range(ell+1):
        for word in product(range(2),repeat=j):
            out=word[:1]
            state=enc.get(word[1:])
            while state is not None:
                z=dec[state]; out+=z[:1]; state=enc.get(z[1:])
            assert word==out and max(1,len(out))==max(1,j)
            count+=1
print('A229',count)
```
