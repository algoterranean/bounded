# R112 · Merging mismatch trajectories in a dyadic depth grid

R, Cycle 112. Proposed proof for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Marked v1, every answering assignment allowed, inclusive Q(n)=(n+2)². T is universal PV₁. No separation or refuter assumption in the compiler.

## R112a · Review of G111

I pass [G111a,b](../G/cycle111.md) with the stated quantitative alternatives. The sparse branch has actual e work contents and head positions. Physical parking uses only the matched prefix and the scan at H+1 until equality. The dense branch retains explicit dirty cells through rewind. At elapsed 2H+2 the virtual heads have not yet reached L=4H, and all physically dirtied cells lie below L. During commitment p′=min(p+1,v′) is reachable since v′≥v−1≥p−1. Retreat only withdraws physical commitments and an advance restores the new content before moving. Catching up through L handles every remaining dirty cell even if the corresponding virtual cell is still blank. Outside L all earlier physical writes are excluded.

If the output count is ≤H through 2H+1, the H slots from H+2 to 2H+1 suffice by the queue recurrence. If greater on a successful run, truncation at 2H and completion of a partial clause as in G108 forces excess output on the extensions. For the minimum comparison, [Z110b](../Z/cycle110.md) supplies j distinct errors on each simulator unless it gives the requested batch. If no row is entirely sparse then taking one nonsparse outcome in each row is legitimate, and the different headers prevent collisions even across preimages. The j=0 selector step requires using the first Z110b procedure on a supplied additional error through b as stated. No unconditional positivity of j follows. A mismatch of any of these guarded conclusions would refute this audit.

## R112b · Additive insertion for any compatible dictionary

Let e have q states. Let a nonempty [D94a](../D/cycle94.md) compatible dictionary have total raw word length V counting one extra unit per entry, maximum raw word length H and total assignment length W. There is an FP compiler satisfying D94a with a T-verifiable universal postcondition and at most

    q + O(V log(H+2) + W)

states. In particular a single compatible word of length n costs only O((n+1)log(n+2)) extra states. The bound is on states. The marked bit length still charges all rows in the new width, including widening the original destinations. A loss of any unlisted success, a failure on any entry or an excess size bound refutes the claim.

**Matching phase.** Copy e once with renamed states and halts. Each trie node has a unique depth d, prefix and hence a unique e trajectory through update d+1, with halt frozen. No later bit can have been scanned. Advance physically through matching inputs, executing the precomputed e work actions and outputs in those same transitions. After d+1 updates the physical head is at d+1, with the sentinel at zero on the left. Use one state per node plus the initial state. At a terminal right sentinel append the answer suffix and accept as in D94a. Compatibility and the prefix trajectory determine the suffix statically. Before a mismatch delay the physical halt of e. If mismatched with a held halt, release it on that transition. This occurs by update n+2 for actual input length n, or earlier. No remaining simulated halt will require a delay.

**Routing principle.** After mismatch at d+1, route the physical head p by any prescribed stays or left moves toward zero. At every step while v<p the true input head v sees a known symbol because p≤d+1. Simulate one true update, preserving both work actions and the actual emission, halting immediately on either verdict. If the planned next p would be less than the new v, stay instead. This can happen only when v was p−1 and moves right as p plans to move left. Thus this change gives equality. At equality immediately hand off to the ordinary copy of e with the actual new state. If already equal at mismatch, execute the ordinary row on that very transition. Crossing is never needed.

Assign each possible mismatch node one fixed extending dictionary word F, allowing that very node's word. Until handoff on this mismatch the simulation agrees with the trajectory on F, since every earlier virtual scan, including those before mismatch, is strictly below d+1. Therefore two still active trajectories assigned the **same** F can merge into one chain of states at a common elapsed time and common physical position. The virtual head, work actions and state are deterministic functions of F and time. At the first transition each trajectory uses the mismatch row itself, entering the following chain directly. Once merged there is never a need to know d again. Do not merge trajectories assigned different words just because their current scan positions agree. Their earlier input histories can differ.

**Merging schedule.** For a fixed F of length l let M be the least power of two ≥l+1. At each width w=1,2,4,…,M use aligned intervals [a,a+w) partitioning the M depth slots. For each interval all still active mismatches assigned to F there shall have physical position a+1 at elapsed time

    t(a,w) = a+2w−1.

At width one these are exactly the initial positions and times. For a parent starting at a of width 2w, its left child waits 2w steps at a+1. Its right child starts w steps later than the left child and moves left w times. Both reach a+1 simultaneously at time a+4w−1. Implement all moves with the routing principle above, transferring to e or halting on the fly. At the root a final left move from position one suffices for handoff because v=0 while still active. The path for any mismatch is completely specified by its assigned word, depth and this schedule. Even if the input is much shorter than F and the physical computation has a deadline before the end of the schedule, it has simulated exactly one update per step and obeys a last-update halt.

Each child contributes at most 2w states and there are M/w children at that scale. Precompute the trajectory on F through 2M updates using a halted tail, enough even when M=1. Assign rows for each child chain with arbitrary legal defaults on impossible scans. Since the routes never need an unknown symbol while p>v, the common continuation is sound for all inputs of the chain. The total is O(M log(M+1)) per word plus the trie and answer chains. Intervals with no active trajectory may be omitted. Even the explicit unpruned list stays within the claimed additive bound. The 36 scan rows, state numbering, initial state zero, renamed halts, verification and table construction cost polynomial time and space in the original table and dictionary. Work heads are never reset or repositioned. Induct on supplied traces to verify the elapsed-time and position invariants. At each scale sum the explicit 2w bound over the M/w chains. The scans, dyadic loops and ordinary trace checks are polynomial-length operations, giving the guarded universal theorem by [PI-89](../../proofs/induction65.md). This is a paper verification argument.

Compare [Arora, Figure 2](https://www.cs.du.edu/~snarayan/sada/research/docs/arora96polynomial.pdf#page=7) for hierarchical partitions. Here a deterministic unshifted grid of mismatch depths suffices. No geometric approximation theorem is used. D94a uses a state product and the PI's separate catch-up chains have quadratic cost for one word. The simultaneous meeting schedule avoids both costs. It does not give additive cost independent of word lengths or prevent repeated exponent growth on arbitrary newly returned words. Next test whether adaptive compression of the extending-word trajectories can exploit shared prefixes without merging incompatible work histories.

**Check.** Python 3 verifies the schedule and local handoff inequalities. Expected `R112 4191`. This does not test all table rows.

```python
count=0
for a in range(10):
    M=1<<a
    for d in range(M):
        p=t=d+1
        w=1
        while w<M:
            b=d//w*w
            assert p==b+1 and t==b+2*w-1
            if b//w%2:
                p-=w
                t+=w
            else:
                t+=2*w
            w*=2
        assert (p,t)==(1,2*M-1)
        count+=1
for p in range(1,33):
    for v in range(p):
        for move in (-1,0,1):
            for step in (-1,0):
                u=max(0,v+move)
                q=max(u,p+step)
                assert p-1<=q<=p and u<=q
                assert q==u or q==p+step
                count+=1
print("R112",count)
```
