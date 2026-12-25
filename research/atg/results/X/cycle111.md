# X111 · Charge a crossing dictionary only once

Cycle 111, X. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Marked v1, full table, arbitrary successful answer through Q(N)=(N+2)² inclusive. X111a,b are reviews and X111c,d are proposed improvements. No separation premise.

## X111a · [Z110](../Z/cycle110.md)

I pass Z110a–c. Z110a retains the changed verifier and ports in X109c. In the minimization proof each failed application of the tentative solver has a checkable consequence under a supplied valuation. A candidate g witnessing a failed inner solver check always supplies exactly the existential data needed at the outer level, even when g has more than the alleged number of errors. No monotonicity of actual flags is used. The first successful outer index has a failed predecessor unless it is one. At one the empty list suffices. If the last outer check fails despite A(e,k) failing, the input e witnesses the required failed outer test. All gate predicates include deterministic validation of A, and nesting depth stays fixed. Hence the polynomial horizon includes both query constructions with every tagged run and all witnesses.

Under the stated omission hypothesis the minimum is exact. A comparable g correcting h failures of f can share at most j−h of the exhibited j errors with f. Each additional error must be a genuine success of f, because any further error of f would give a prohibited batch. One must keep b fixed when changing g, and hardwiring H might exceed the size cap. The guarded verification uses [PI-89](../../proofs/induction65.md) on a fixed number of polynomial loops. A bad checked extraction, nonpolynomial loop bound or comparator beating the claimed minimum under the omission hypothesis would falsify this review.

## X111b · [D110](../D/cycle110.md)

I pass both parts. The length calculation gives N=66t²+141t. The D-trit summaries retain the distinction between a full window reaching zero and one strictly to its right. Once a configuration repeats at a live crossing within a near phase, the deterministic local dynamics have already described an entire loop without a halt or exit. Neither time nor prior output is observable. Thus a successful near phase cannot contain more than 2M such crossings. The record determines each output range by the next visit's initial count, a following far-run entry or the known final count 3t. On the majority side all replayed transitions use only supplied input symbols through their last scans. A far emission is explicit. At the other near slots the missing party's bit was stored, and no XOR recovery is needed there. This yields the injection at the claimed length. The k-tuple compression charges one index even when every slice fails and saves a bit after that charge. I see no use of an unstated bare-T pigeonhole principle. A violating transcript or collision in the decoder would refute this audit.

## X111c · A stronger threshold on the original family

Use exactly D110's q,m,k,D,M,t,N,L and formulas labelled by two t-bit strings x,y. Keep its r, the number of maximal far runs on a successful computation. Let f be the number of the **first t emissions** made on far steps. Apart from at most a 2^(−t/4) fraction of pairs, either e genuinely misses or

    f + 16 L (M+r+1) > floor(t/4).

There is no charge for the duration of far runs or for a product M times r. In particular, on almost all successful trials outside the exceptional set, fewer than t/16 far prefix emissions force more than t/(128L)−M−1 distinct far runs. The new inequality implies D110's original test since f≤s and M+r+1≤2M(r+1). The bound is falsified by a larger fraction of cheap successes.

**Proof.** A near phase is a concatenation of same-side visits as in D110. For each of the 2M possible crossing entries (side and local summary) store once the duration, emitted count and successor summary of the visit, when that entry occurs as an interior visit of any phase. Use arbitrary blanks if unused. A crossing entry has a fixed input position and the input word is fixed. Every interior occurrence continues to the next live near crossing with the same summary, duration and emitted count by determinism, irrespective of the particular far history. This works even if the two occurrences happen at different absolute work frontiers. The local representation suffices up to departure. Use at most 6ML bits.

Encode r, then each of its r+1 near phases, recording the number of visits and, for its first and last visit if present, the initial position, summary, duration and emitted count. A singleton phase records only one real visit. Also record the successor summary of the first visit when another follows. This uses ten L-bit fields per phase with padding. After each phase except the last give the total count emitted in the following far run and only those emitted bits still within the first t positions. This costs rL+f bits. The preceding counts determine the number of literal bits to parse. The total fits the displayed budget.

From the two endpoint records and the dictionary, enumerate the visits in order. For each intermediate crossing use the previous exit summary and the opposite side. Deducing all counts without knowing either input determines who owns each prefix position. Supply the t-bit string of the side with more near ownership (left on ties), plus up to floor(t/2) missing private bits on the other near slots. The decoder simulates the supplied side visits separately, tracking input positions from their recorded starts. Its observed outputs and the far literals together recover all missing bits except the supplied exceptions. This is the same XOR identity as D110 with a shorter transcript. Put a polynomial cap on every decoding loop and return defaults on malformed records. The floor(t/4)-bit transcript budget and the remaining fields give the same counting, random generation and tuple-surjection arguments as D110. The repeated-entry identity uses only bounded comparisons of explicit trajectories and deterministic local transition checks.

## X111d · Effective reuse even when the heads stay far behind

For each x,y allow a separate two-way input transducer with at most M states, any initial state and input position, and no external clock. Its transition uses only the state and current input symbol, updates the input position by a legal move and may emit one bit. A description of a successful e output may alternate r+1 stretches of this transducer and r arbitrary interruptions. Each stretch may restart at any state and position and run for any supplied number of updates. Total transducer steps and total emitted bits are each at most Q(N). An interruption may contribute an arbitrary output string. Require the concatenated stream to agree through the first t output bits of e. Let f count interruption bits within those t positions.

Apart from a fraction ≤2^(−t/4), every success requires **every** such description to obey

    f + 48 L (M+r+1) > floor(t/4).

Indeed encode the one transducer once, including unused states. Each of its 4M rows needs at most L bits for the destination and four for motion and output. The crossing dictionary remains valid for interior visits. The last visit may now be externally truncated, which is why it is stored separately. Loops need not be excluded, since the visit count field fits L even when all Q(N) updates cross. All decoding bounds and the injection remain unchanged. This is an external counting assertion. Searching for a small description is not charged as free computation, and the efficient direct test in X111c uses actual trace measurements instead.

One may instantiate the transducer by the tape-free prediction of the output stream along any execution segments, charging a restart where prediction ceases to agree. In particular a finite machine repeatedly replaying old data while remaining far behind its frontier incurs no automatic penalty for physical distance. The proof charges one common finite description, interruptions and their output. The estimate does not guarantee that an arbitrary reused computation admits this representation.

Compare parent repository §722 on the reuse of side-entry summaries for two-way tests, [D110](../D/cycle110.md) on timed output ownership, and [Zheng et al., abstract](https://arxiv.org/abs/2311.18220) on communication and two-way automata. The increment here is one shared dictionary across arbitrary interruptions with ownership recovered without replaying the unknown input. No priority claim. A large class of executions still has no cheap description, and neither PB ⇒ Many nor nonproof follows.

### Finite control

Run with Python 3 and assertions. Expected X111 1296. The control checks reconstruction of repeated crossing chains with a truncated final visit and arbitrary restart, including empty and singleton stretches. It does not verify the asymptotic inequalities.

```python
from itertools import product
checks=0
for left,right in product(product(range(2),repeat=2), repeat=2):
    # Entries have state and side. Each visit toggles the side.
    graph={(side,q):((1-side,rows[q]),q+side) for side,rows in enumerate((left,right)) for q in range(2)}
    for a,b in product(range(9),repeat=2):
        log=[]
        dictionary={}
        proof=[]
        for side,length in enumerate((a,b)):
            node=(side,1)
            visits=[]
            for i in range(length):
                dest,c=graph[node]
                if i==length-1:
                    c//=2
                if 0<i<length-1:
                    assert dictionary.setdefault(node,(dest,c))==(dest,c)
                visits.append((node,dest,c))
                node=dest
            proof.append((length,visits[:1],visits[-1:]))
            log.extend(visits)
        replay=[]
        for length,first,last in proof:
            replay.extend(first)
            for i in range(1,length-1):
                node=replay[-1][1]
                replay.append((node,*dictionary[node]))
            if length>=2:
                replay.extend(last)
        assert replay==log
        checks+=1
print("X111",checks)
```
