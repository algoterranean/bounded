# A120 · Safe removal of moving work tapes after a certified state

A, Cycle 120. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Original full marked [v1](../Z/cycle32.md), two ternary work tapes with hidden walls, arbitrary accepting answers, inclusive Q(n)=(n+2)². No hardness premise. A120a is an audit. A120b,c are paper results for independent review.

## A120a · Audit of E119a,b

I pass [E119](../E/cycle119.md). A counterexample to the review would be an incorrectly shortened halting run, a block requiring a hidden scan or a failure of the stated transfer.

* Lower-bound mode can lose information without confusing an exact zero with an uncertain one. At an uncertain left movement the literal action supplies the wall rule for free, and the tape's cache is cleared. No relative update is needed across the uncertain movement. On an ordinary block every logical scan is either the first one or transported from a known cell. A newly reached unseen cell can only be an endpoint. Repetition of the augmented state implies repetition of all logically needed information until an event. The exterior positions need not be equal for this argument.
* A position changed at the end was scanned, hence its initial trit was known. Even a write on the last update occurs at a step start. Projection of the original work walk into the convex hull of the start, changed positions and target preserves every required step-start visit. The walk can be padded at its endpoint, preserving incidental scans. The whole convex hull lies on the real tape because the logical run reached each extreme. No position certificate is needed on the compiled walk. The two tours and direct input walk may run concurrently with the output chain. On a single uncertain step append and halt are native actions. Optimality concerns exact live endpoints and positive duration only.
* The outer [PI-132](../../proofs/original117.md) switch observes the **compiled** prehistory. An interior uncompiled sentinel scan need not coincide with a physical one. A switch at the actual first sentinel of the compiled table still starts exactly the correct virtual computation, since all preceding transitions read identical scans. On short words a conflicting early output of the compiled table defeats its own extensions and hence defeats the original by success preservation on each. A loss of the output prefix timing relative to the original is harmless.

## A120b · Discarding a physical tape at a certified transition

Fix E119a's parameters and any nonempty designated subset S of work tapes. Put D=c·bitlength(m+k+2) for fixed integer c≥1. For every valid f there is an FP recompiler with the following guarantee on **every** halting trace of f. It preserves the verdict and answer, and its time C′ satisfies

    C′ ≤ C,
    C′ ≤ (6B+7)(1+U′+2H′)+y.

Here C is E119a's exact cost for f with the same B,M. Compute U′,H′ as before except ignore scans and uncertain moves on S starting on the first step with the certificate below. A falsifier can be any altered answer, either failed inequality or a superpolynomial table. The certificate is tested before that step's scans, including at initialization. The guarantee applies without any promise that such a certificate is ever reached.

**Tape summaries.** In control maintain two summaries per designated tape.

1. Retain the last D work cells ending at the greatest visited position, or the whole prefix if shorter, plus the head offset from that frontier. Record whether the left edge is zero. On a write update the corresponding trit. On an advance into a fresh site append a blank and drop the oldest trit if necessary. A left move past the retained edge stalls at the wall if this is zero, and otherwise loses the summary permanently.
2. An all-blank flag holds from initialization until the first nonblank write. With this flag the scan is still known even if the first summary was lost.

Both use at most polynomially many states. When both sources of information are lost use an unknown symbol, hence allow all three trits. In this case both summaries remain lost. We never need the exact depth of an abandoned cell. The first summary can accommodate unlimited rightward progress with arbitrary trits and reversals of depth <D. The second permits arbitrarily many long reversals while all writes remain blank.

**Certificate.** Start with all pairs of a live f state and a vector of summaries (retain only locally consistent encodings). Repeatedly remove a pair if for any assignment to the input and non-designated scans the following condition fails. For all allowed designated scans the row must give one common visible action (input movement, surviving work actions, output and destination including halt). At a live destination all allowed rows must yield the same next vector of summaries and the resulting pair must still belong to the set. No condition on next summaries is needed on halt. An impossible combination of summaries may conservatively be removed. Retain every combination covering an actual prefix until a stated deletion applies.

This decreasing iteration stabilizes in polynomially many rounds by counting pairs. For a surviving pair every possible next observation either gives a halt or moves to another surviving pair. Induction therefore allows the physical tapes in S to be abandoned permanently. Before entry the real work actions update the summaries while simulating f. After entry the designated scans are ignored. Use the common visible action and common updated summaries. This produces the exact logical actions on all other tapes and output. In particular the construction can delete a head even on a table with unrelated branches requiring its full storage. No guess about those branches is needed.

**Combined compiler and the first inequality.** Run E119's block construction on this augmented control, with the original B,M. Never erase the input. Once the certificate applies, the designated tapes require no scans, certified positions, writes or routes. A step uncertain on any remaining tape is a singleton. All non-designated and still necessary initial scans have exactly their old histories. The test for activation, or a switch between summaries, needs no new block. A repetition in the augmented prediction process again prevents a halt. This includes predictions extending arbitrarily far along a fresh ray while the physical head remains stationary.

On a live block reaching the certificate partway through, omit the entire endpoint requirement on S. The unrolled prediction already has all the designated logical scans and writes needed until entry. Do not actually move those physical heads or write them during that block. Their unneeded endpoint contents cannot affect any subsequent visible action. Compute ordinary tours only on the surviving tapes, retaining every old endpoint obligation there. At a live endpoint entering the certificate exactly at the next step, retaining the original obligations is also safe. At halt use the output-only schedule. At an uncertain singleton before activation simply use the literal transition.

No new boundary has been introduced. Each new block is a union of consecutive E119 blocks. If it includes an original uncertain step on a now-erased tape, the old singleton still gave an actual paid update. On a surviving work tape the concatenated old tours give a walk to the required endpoint, visiting every net-changed trit at some step start. The input displacement is at most the sum of old durations and the same holds for output count. At a halt the positive-duration and output requirements alone suffice. Hence the new maximum is at most the sum of the old costs. This proves C′≤C. The second bound follows from E119a's range argument on all surviving tapes. On the portion before activation the original cache rules are unchanged.

Construction costs polynomially many augmented states and rows since the number of summary vectors is 2^O(D) times a polynomial. The deletion algorithm enumerates a constant number of scan choices per pair, then the finite orbit and route calculations proceed as in E119a. All 36 rows per allocated state are present. Halt numbering and marked width are charged anew. There is no probe, initial traversal or flush after a halt. The upper bound and correctness are guarded paper arguments in T=universal PV₁ by length induction on the deletion arrays and explicit traces and [PI-89](../../proofs/induction65.md) conservation. The exact external comparison uses E119's shortest paths. Even the path search can be checked by level arrays on the finite subset graph.

## A120c · A strict gain and transfer

Let F contain n/15 copies of the positive unit on name one, n a positive multiple of 15. Use Q(n) consecutive live states in a chain, each keeping input and work tape two stationary while moving work head one right and writing one. On the last update also emit one and accept. To exclude mere syntactic independence, on a nonblank head-one scan instead reject. The tape-one scan always sees a fresh blank. E119a pays Q(n), since each step reads a missing work trit. With S={1} every reachable state and its frontier summary survives deletion under all remaining observations. The entire trajectory is one halting block with only one emission. Hence C′=1. This is a strict improvement even though the original touches a new cell every step. Two moving fresh heads can be handled by the same construction with S={1,2}. An application to [X115c](../X/cycle115.md) still has to pay for its independent input motion.

Apply A120b to the stationary shortening in E119b. Then [PI-132](../../proofs/original117.md) yields a batch or the same actual late partners with profiles measured on this new continuation and

    Q(|G|) < C′ ≤ min(C, (6B+7)(1+U′+2H′)+y)

on every such tagged success, including the identical-partner case. PB gives existence, a correct FP selector gives extraction, and the guarded comparisons use the verified version under a T-verified selector. No assumption of access to an entire trajectory is made by the running program. A counterexample to either the example cost or the strengthened implication would overturn this claim.

The closest predecessors are [D110a](../D/cycle110.md)'s frontier representation and [D111b](../D/cycle111.md)'s finite model of a refill. Here a closed set of descriptions licenses a permanent change of the actual program on any certified branch. Compare [Cousot and Cousot, abstract](https://www.di.ens.fr/~cousot/COUSOTpapers/Unpublished-FP-77.shtml) on fixed point analysis for context. The finite iteration is proved above, with no priority claim. A branch which stores unpredictable trits and might later demand distant cells can still defeat the certificate. A next test is an erasure rule tolerating such demands by materializing a smaller representation before the first uncertified read. PB ⇒ Many and the two independence implications remain open.

**Finite check.** Python 3 with assertions, expected A120 26244. This tests the frontier tracker against a full tape under all movement and blank/binary writes specified below. It does not test the whole compiler.

```python
from itertools import product
count = 0
for D in range(1,5):
    for path in product(tuple(product((-1,0,1),(0,1,2))), repeat=4):
        x=front=off=0
        tape=[0]*6
        tail=[0]
        atzero=virgin=True
        for step,trit in path:
            if tail:
                assert tail[-1-off]==tape[x]
                assert off==front-x
            if virgin:
                assert tape[x]==0
            virgin &= trit==0
            if tail:
                tail[-1-off]=trit
                if step==1 and off==0:
                    tail.append(0)
                    if len(tail)>D:
                        tail.pop(0)
                        atzero=False
                elif step==-1 and off==len(tail)-1:
                    if not atzero:
                        tail=[]
                else:
                    off-=step
            tape[x]=trit
            x=max(0,x+step)
            front=max(front,x)
        count+=1
print("A120",count)
```
