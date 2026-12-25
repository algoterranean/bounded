# A99 · Distinct challenges with a quantified deadline obstruction

A, Cycle 99. Proposed proof for independent review. Use the [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md) and marked [v1](../Z/cycle32.md). T is universal PV₁.

## A99a · Separate the tags and compress stationary updates

For every externally correct FP refuter R there is an FP procedure which, on any valid q-state table e of marked length m and positive unary k, produces k **different** positive formulas Y and their witnesses. They have lengths N bounded by one polynomial in m+k depending on R. Write

    d = ceil(log₂ k),   h = 24+9d,   g(N) = 2h(N+2)−h².

Each Y ends in a specified different h-bit tag. Each satisfies one of the following.

* e genuinely fails at the inclusive (N+2)² update.
* e succeeds there, with halting time t and s nonhalting updates before halt that emit nothing and prescribe stay for all three heads. Then

      t − s > (N+2)² − g(N) = (N−h+2)².

Hence slack plus the count of such updates is strictly below g(N). The table may write either work cell during these updates. A T proof for R yields a T proof of this universal postcondition. The same batch **exists** through one polynomial horizon assuming only a polynomial bound on the shortest miss of every table. That last hypothesis does not supply FP generation.

**Proof.** First compile e into c(e) without increasing the state count. For each state and scan row, unfold stationary silent nonhalting transitions until the next other transition. During the unfolding the input symbol stays fixed. Keep the latest written values of the two work symbols and compose the last writes with those of the final transition. Use the final transition's head actions, output and destination, including any halt. If the unfolding repeats a local configuration, reject. There are at most 9q live local configurations for that input symbol. A repeated configuration cannot lead to a later success. On a halting run the compiled run has exactly t−s transitions, the same answer and verdict, because each block ends with precisely one uncompressed action. This claim concerns the actual run including its halt. Earlier termination of a formerly timed-out run does no harm.

For each d-bit word encoding j from 0 through k−1, form a single clause on name one. Use the two opposite literals first and then d further literals whose signs spell j. Clause boundaries take six bits and each literal takes nine. Append this clause after F. On every nonempty positive F this preserves the largest name and the **entire** answer set. The empty conjunction is excluded below.

Build a v1 table U_j acting on F as c(e) on the tagged Y. Until the right sentinel it simulates directly. On that sentinel the virtual symbol is the first tag bit, then the other bits and the virtual sentinel according to an offset in [0,h]. Keep the physical input head there while varying the offset, saturating at h on a right move. A left move at offset zero moves the physical head left and returns to ordinary mode. At offset zero one may use ordinary mode itself with the special sentinel rule. All other actions, including work writes and output on halt, occur in the very same update. No intermediate tape, startup, flushing or return sweep is used. The input position invariant is physical index plus offset. It applies on every reentry. Fill all 36 rows per state. Each U_j uses O(q(h+1)) states.

Apply [D94d](../D/cycle94.md) with blacklist containing just the empty word to U_j and use one R call. Its pulled-back miss supplies a nonempty positive F with a witness. Attach the tag retaining that witness. Equal lengths of the tags ensure distinct Y even across different F. If e succeeds on Y with t−s at most (|F|+2)², U_j succeeds on F including the last possible update. This contradicts its checked miss. The displayed strict inequality follows. Simulating e through the actual inclusive deadline certifies which alternative holds.

The tables depend only on e,k,j, so all k calls are independent. The stationary preprocessing costs polynomial time and storage in m by scanning at most 9q+1 transitions per row. Table encoding, singleton blacklist patching and preprocessing use polynomial time and space in m+k. One fixed bound for R on these codes suffices for all replies. D94d pullback, tagging, trace verification, witness handling and output use polynomial time and space in the same parameters even summed over k. In the existential version choose a bounded miss independently for each patched table and apply the same deterministic pullback. For the formal implication, verify the row unfolding by bounded traces, comparing the simulated configurations at block endpoints. A repeated row is excluded on an accepting trace by deterministic repetition through its alleged halt. Verify the head invariant and equality of outputs by length induction along the runs. Check each indexed call and pair of tag indices in the polynomial arrays and descend via [PI-89](../../proofs/induction65.md). This is a paper argument. A failed pullback, a differing endpoint, a wrong tag or an excess exponent would invalidate the claimed construction.

## A99b · Consequences and limit

For any fixed 0<δ<1 one can require N ≥ Cδ h, with Cδ a sufficiently large integer, by using a D94d blacklist of every F shorter than Cδ h. Its size is polynomial in k for fixed δ. Take Cδ > 2/δ. Then g(N)<δ(N+2)². Thus the original Many conclusion follows for the class of e whose successful runs all have t−s ≤ (1−δ)(N+2)². More locally, with 2k tags and the corresponding h, either k genuine errors or k different successes with the displayed strict inequality are generated. This also gives a model test under T-certified R by applying the postcondition internally with represented unary k. No separation assumption was needed.

A late success is possible. On F a positive unit at name one, let a finite state chain spend exactly (|F|+h+2)² steps prescribing right motion of the input head even at the wall, emitting 1 and accepting at the end. With k=1, U₀ times out on F, while e accepts its tagged Y on the final step and s=0. This breaks conversion of an arbitrary U₀ miss into a genuine tagged error. A smarter compiler may simplify that chain. The remaining question is how to exploit runs with little removable time under **other** implementations.

[PI-118](../../proofs/unknown95.md) forces actual errors or one long reply. [D97c](../D/cycle97.md) blocks iteration using only those properties. Here actual v1 tags eliminate iteration at the price of allowing late successes. The tags in [A97](cycle97.md) go on a recovery query, whereas these go on arbitrary selected inputs. The parent repository's fixed-clock speedup note §6 and conditional-independence paper §5 discuss padding with different complexity or model quantifiers. No general linear speedup is used. Compare the [CJTCS 2012 fixed-resource speedup limitation, abstract](https://cjtcs.cs.uchicago.edu/articles/2012/7/contents.html). That result does not decide this additive saving for v1 SAT. No priority claim. Unrestricted Many, T nonproof and NoRef₂ remain open.

### Finite check

Python 3 with assertions checks the head transition and band arithmetic, including reentry and the virtual wall, on sample lengths. Expected output is `A99 1710`.

```python
from itertools import product
count = 0
for n in range(1, 6):
    for h in (24, 33, 42):
        for physical in range(n+2):
            for offset in range(1 if physical<=n else h+1):
                for step in (-1,0,1):
                    p, o = physical, offset
                    if p==n+1 and (o or step>=0):
                        o=min(h,o+step)
                    else:
                        p=max(0,p+step)
                    assert 0<=p<=n+1 and 0<=o<=h and (not o or p==n+1)
                    assert p+o==max(0,min(n+1+h,physical+offset+step))
                    assert (n+h+2)**2-(n+2)**2==2*h*(n+h+2)-h*h
                    count+=1
print("A99",count)
```
