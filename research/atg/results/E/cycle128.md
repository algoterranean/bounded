# E128 · Folding the read-only input on repeated returns

Cycle 128, E for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), full marked [v1](../Z/cycle32.md), any verifying answer through inclusive Q(n)=(n+2)². Mathematical submission for review. No separation assumption.

## E128a · Anchor using occurrence depth, with arbitrary continuation

For each fixed c,d≥1, every valid program e of full marked size m and unary k≥1, choose integers 1≤B≤c·bitlength(m+k+2), 2B<P≤(m+k+2)^d and 1≤M≤(m+k+2)^d, and either input sentinel. There is an FP compiler preserving the output and verdict on **every halting computation**, irrespective of input reversals, work movement, stalls, recoding, or later reuse. Its running time is at most t−s, with t the original duration. Among other savings, s counts all nonhalting silent updates where both work actions prescribe stay and the input move starts and ends within the B-edge neighborhood of the chosen sentinel during each certified visit defined below. This includes the move leaving the sentinel itself. A later halt need not return to the anchor.

Measure physical input distance x from the chosen sentinel, with the other sentinel at n+1. Start the monitor at the first scan of the chosen sentinel. An anchor is x=B. Learn the input through x=2B during the first outward exploration, including any reversals. Disable the optimization on words of insufficient length n<2B. Before learning, execute ordinary rows. Use the signature W at positions B+1 through 2B in order of increasing x. The candidate intervals have endpoints a=B+jP and a+B, j≥0. Only intervals completed by the physical input path count. The home interval is j=0. A signature is the word on positions a+1 through a+B, including the far endpoint.

Track x modulo P using the visible sentinels. A complete passage starts on the last departure from either endpoint, then visits the other endpoint without an intermediate visit to either. Discard incomplete returns. Compare W bitwise during a passage using the absolute offset within the interval. Outward check the far endpoint on arrival, inward on departure, using the scan before the next action in either case. Interior reversals preserve all data. Stays at an endpoint have no effect. The home interval on its first complete ascent is known by construction, so learning W and recording that match happen together.

Maintain the number of matching intervals whose last complete passage was outward, initially zero. Update by +1 on matching outward passage and −1 on matching inward passage. Crossings of one interval alternate, so this counter is exact. At overflow past M disable folding until a genuine physical visit to the chosen sentinel, when the counter is reset to zero. At a matching inward completion with counter now zero and no overflow the controller is definitely at B. Indeed if j>0, the home interval must still be crossed outward. This proves certification even when there are many collisions. In particular if the full input contains at most M matching aligned intervals including home, every complete inward home crossing certifies, regardless of how often any interval is crossed. No knowledge of this last condition is needed for correctness.

**Fold.** On certification retain the physical input at B. Simulate the input at logical coordinate v in [0,B] using the retained word and the known sentinel. This is a certified visit until a move from B to B+1 ends it. On that update move the physical input outward and resume the ordinary passage monitor. The physical crossings remain correct since all omitted input movement stayed on the home side of B. At the next certification the same procedure applies. Even a halt inside the omitted interval causes no restoration. The two original physical work tapes execute each action literally, including arbitrary movement into unknown cells or clipped moves. The logical input never needs a symbol outside the recorded region except after the physical cursor itself reaches it.

Finally apply [A99a](../A/cycle99.md) to the resulting table, shortening all nonhalting silent transitions prescribing no physical movement. Every update counted in s now has this form. At each compressed row the first physical action includes the latest writes and any emission. Repeated silent stationary configurations cannot precede a halt. No unknown work displacement is being inferred from a stay at the native wall. There is no startup, probing or final flush. The stored input, comparison flags, modular position, counter, finite passage state and simulated state have poly(m+k) combinations. Even enumerating every silent orbit from each of the 36 scan rows, including unused combinations, shifted halts and new destination widths, gives polynomial cost. A false certified anchor, altered answer or late halt on any table would falsify the assertion.

Compared with [PI-135](../../proofs/marker121.md), the displaced work cache and synchronization premise disappear here. Identification uses a signed count of actual read-only occurrences. [E119](cycle119.md) drops symbols beyond its local radius. Here a remote endpoint can be retained indefinitely and used without requiring the virtual work endpoint after a whole excursion to be predicted. Unlike [PI-125](../../proofs/unit110.md) or [PI-126](../../proofs/path111.md), there is no restoring charge even for trajectories failing the occurrence bound. The new test compresses a different part of execution. It need not improve the time when a work head prescribes motion on every turn.

## E128b · Saturating shuttles become inexpensive on a tagged family

Use the actual [E112c](cycle112.md) sweeping program on its [D110](../D/cycle110.md) inputs with the indicated clause order and arbitrary bits x,y. Take h=24+9 ceil(log₂(2k)), B=10h, P=4B, M=1 and the right sentinel. Choose c,d in E128a large enough. Append twenty h-bit [A99](../A/cycle99.md) tags, in any order, to the D110 word. Write N for this whole length. For parameter t of D110 sufficiently large with t≥10B, all such inputs give on-time successes whose recompiled time is ≤Q(N−h). This gains the full deadline difference despite the original success on the very last update. An extra matching exterior interval, a missing eligible return or an insufficient gain in this family refutes the claim.

The first B bits encountered from the right are ten tags, and the signature consists of ten more. Every exterior candidate lies inside the untagged D110 region, except possibly for a missing or sentinel endpoint. Because B,P and N are multiples of three, data intervals are compared in identical token alignment. An occurrence would contain a complete clause with both signs on name one. All old clauses are units or clauses on three different names, so such an occurrence is impossible. During pass two the right signature is learned. On every odd pass from pass seven onwards reaching the right wall, the inward home crossing certifies. On each complete pair with the following even pass, the 2B moves from distance B to zero and back include at most one work movement on departure from the right sentinel. The other tape has finished its data duties. No output occurs then. Use the E112c filling preserving work positions after pass five except for the clock motion. Thus at least floor((N−4)/2) visits each save at least 2B−1 by E128a. This exceeds 2h(N+2)−h² for N≥20B. All normal continuations of the same table on other inputs are protected by E128a.

**Transfer and limits.** Use E128a as the ordinary branch in [PI-132](../../proofs/original117.md), applying the tags to this recompiled table. If PB holds, obtain a batch or real surviving tagged successes whose s plus unused time is strictly below 2h(N+2)−h². A true FP selector gives the corresponding uniform extraction. For a T-verified selector the finite comparisons, alternation, count updates and correspondence of physical and virtual input scans are length inductions on the supplied traces with [PI-89](../../proofs/induction65.md) conservation for the guarded implication. The paper proof makes no assertion of machine formalization. The compiler operates on the actual tagged inputs of PI-132 before virtual wrapper simulation. The nineteen earlier tags in the example are part of its chosen base word. A refuter need not choose these base words. Arbitrarily many identical aligned occurrences, single-pass computations or fresh work movement can defeat this particular saving. No unrestricted Many, independence or priority claim follows. Next test whether a cost can be recovered on frequent but periodic suffixes without an occurrence bound.

**Reproduction.** Python 3. The checks contract the gaps between intervals and test the signing rule and sample deadline comparisons only.

```python
from itertools import product
count = 0
for n in range(1,7):
    for rest in product((0,1),repeat=n-1):
        labels=(1,)+rest
        for steps in product((-1,1),repeat=9):
            pos=depth=0
            for step in steps:
                new=max(0,min(n,pos+step))
                if new>pos:
                    depth+=labels[pos]
                if new<pos:
                    depth-=labels[new]
                    if labels[new] and depth==0:
                        assert new==0
                assert depth==sum(labels[:new])
                pos=new
            count+=1
for h in range(24,200):
    B=10*h
    for N in (20*B,20*B+1,40*B):
        assert ((N-4)//2)*(2*B-1)>2*h*(N+2)-h*h
print("E128",count)
```

Expected E128 32256.
