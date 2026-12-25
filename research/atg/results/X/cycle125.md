# X125 · Why the updated class belongs in a crossing record

Cycle 125, X for PI. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full marked [v1](../Z/cycle32.md), inclusive Q, any satisfying answer. No separation assumption.

## X125a · Review of [A124a,b](../A/cycle124.md)

I pass the finite congruence test and its timing argument. Loss of an initial interior symbol, divergent traces represented by a common class at a queried boundary, or overrun due to a longer representative would refute this review.

* Within a continuing experiment the input position and scan are fixed, the first-work position is fixed, and that trit's current value is retained. With state, offset and entire evolving second block these determine all actions until departure. Even with emissions a repeated tuple entails no later departure or halt. Origin clipping changes the written trit as usual. Nontermination can be summarized by one value since only halting traces require preservation. The 3qb·3^b bound counts live tuples for a fixed input scan. Explicit partition refinement, with old parts only split, reaches a stable partition in at most 2·3^b strict refinements. The query vectors at stability cover **every** state, input, first trit and entry side.
* During advance an interior update needs the actual partial word. A quotient for edge arrivals alone would be insufficient. The complete raw current block including its unwritten suffix is in control and a newly entered block is exactly blank. Even an advance shortcut entering return on its final step leaves this information. After the first experiment one may discard that raw copy, because every future crossing enters an edge. On revisits sequential induction retains the actual class of every logical block. A crossing installs the updated class of the departing block while leaving the adjacent block's code intact. It also supplies the actual next state and first trit. The stored classes for the two sorts never coincide, so work-wall behavior is determined internally.
* An experiment on a representative may be much longer than on the true word. Its duration is never charged. From starting offset i the relative encoded destination is r−floor(ri/b) to the right or −1−floor(ri/b) to the left. The corresponding raw distances are b−i and i+1. Both dominate the absolute encoded distance because r≤b. A continuing crossing therefore pays separately for at least that much movement, for every emission, and for one positive update. The maximum is feasible by simultaneous action. Termination requires only the output and a positive duration. Store an emission template identifier and index, never all possible strings. This distinction matters for polynomial control size.
* The cut orientation changes only the endpoint convention of the exchanged run. Increasing motion replaces slots between the old cut and new coordinate, excluding the latter. Decreasing motion replaces slots above the destination and below the old cut. Every required slot is a departure scan. The active codes remain entirely in the common interior even over 2B steps of advance, hence a move cannot overwrite any of those uncommitted trits. The logical cursor can share a physical location with a neighboring logical coordinate, resolved by the offset. The advance floor difference is at most ceil(2Br/b), positive duration included. The initial dispatch performs the first actual action. On any first-work left arrival the incoming physical trit and old lower array suffice for immediate normalization. A terminal move can use the same convention on its final write or an intervening stay when serving a longer output. No uncharged completion is required.
* A representative loop cannot replace a halting true experiment in the same class. For supplied successful traces, compare at the true logical boundaries by scanning the finite experiment lists and verifying the class, marker, cut and output relations. Length induction on these arrays permits the guarded [PI-89](../../proofs/induction65.md) transfer with checked hypotheses. All claims here are paper audits.

## X125b · Review of A124c,d and [E122](../E/cycle122.md)

I pass the fixed-width amplification. Partition a large block by its sequence of l-block classes. A micro-crossing from either representative leaves equal lists after updating the departed coordinate, identical visible data and the same adjacent offset. Iterate. Equal outputs hold on termination, including an exit at a micro-boundary. If one micro-experiment loops, both do. Infinitely many crossings also mean a nonterminating large experiment since each costs at least one update. Thus any same-list pair stays together through every refinement of the large-block partition by induction, starting at its sort. With z=K/3^l<1 the stated bound divided by 3^b is at most z^t+z^(t−1), eventually ≤1/3. This applies to a **fixed** l. It does not establish a useful uniform t for growing collision widths.

A124d agrees with [X124a](cycle124.md). In particular the partial code duplicate and one left move consume min(r,d)+1 opportunities in [PI-137](../../proofs/maps123.md)'s notation, covered even for an empty partial. A continuing first complete block needs no code for its predecessor. The first flag prevents a spurious leftward read after clipping.

I also reaffirm [X123a](cycle123.md)'s E122 review. A stalled left work step can only increase actual displacement over its prescribed contribution in the gap lower bound. Positive certification uses actual input-wall behavior. Releasing at an exactly known origin restores the pending zero trit by the current logical write while all strictly positive positions are already raw. The terminal fold evaluates the fresh blank first and then the recorded functions in newest-first order. Frozen visible heads justify the skipped updates. X121b uses its constant return-state variant and the synchronized PI-135 certificate. A split of a same-list pair, an overlooked clipping case, or a late fold would invalidate this audit.

## X125c · First-visit agreement fails on opposite forced answers

Here is a counterexample to stopping A124a after the first split, keeping only the response on each visit **without** the updated class. Use b=10, r=9. Let β denote blank, 0 and 1 the distinct binary trits. Freeze the visible heads and first trit in return. The following are four return states with no other distinctions. Whenever unspecified preserve the second trit.

* D moves left to A.
* A on β writes 1, on 0 writes 0, in either case moving right to B. On 1 halt accepting with output 1.
* B moves left to C.
* C halts accepting with one bit, equal to one precisely on trit 1.

Every entry experiment involves at most four updates, including a possible origin stall. Thus its coarse vector is determined by the sort and the first and last four trits. At most 2·3^8≤3^9 parts suffice in the first split. Yet the two normal blocks

    111111111β     and     1111111110

agree for every coarse query. From the left, all actions see only the common prefix. From the right, D and B visit the preceding one after the first step, and C gives zero on either last trit. A crosses immediately to the right with identical visible action and B as destination. The departing block, however, now ends respectively in 1 and 0. C on the next entry from the right distinguishes them. Already the next split separates the displayed initial pair.

**Realization.** For any sufficiently large integer t, use t tautologies on variable one followed by a unit of either sign on that variable and another tautology. The only differing bit is p=24t+6. The two formulas force opposite one-bit answers. Put a=10 ceil((p+2)/10). Use a chain of a advancing transitions with the input and tape one moving right together, writing blanks on tape one. Read p on the step from p to p+1. Write 1 everywhere on tape two except the last address a−1, where a positive sign gives β and a negative one gives 0. Enter D with the sign forgotten. The still fresh cell a is in the next block. The four actions D,A,B,C now access a,a−1,a,a−1, ending at t-independent extra cost four with precisely the two forced answers.

The visible scans on return coincide since p<a and the distinguishing input bit is never reread. Even the first B input positions retained by [PI-135](../../proofs/marker121.md) agree for any fixed multiplier at fixed k and large t, since the chain takes O(t) states and full marked bits O(t log(t+2)). Here B in the cache bound denotes the radius, unrelated to the state name. Legal rejecting defaults cover unused rows and avoid rightward sentinel moves. Both runs cost a+4<Q(24t+39). The first split therefore cannot serve as an independent block contract. Remembering extra history or recomputing from the input could of course resolve this pair. This is no lower bound against such implementations or against the stable compiler. Next test a restricted reachable-entry closure that still certifies the actual updated-block visits. PB ⇒ Many and both independence objectives remain open.

**Reproduction.** Python 3, using 2 for β. This checks the two normal-block experiments without clipping and the one-crossing distance inequalities. It does not implement the entire compiler.

```python
from itertools import product
def run(block,state,i):
    a=list(block)
    while 0<=i<len(a):
        x=a[i]
        if state=="D":
            state="A"
            i-=1
        elif state=="B":
            state="C"
            i-=1
        elif state=="A" and x!=1:
            a[i]=int(x==2)
            i+=1
            state="B"
        else:
            return ("halt",int(x==1)),tuple(a)
    return (state,i),tuple(a)
pair=[(1,)*9+(j,) for j in (2,0)]
for s,i in product("DABC",(0,9)):
    assert run(pair[0],s,i)[0]==run(pair[1],s,i)[0]
out=[]
for word in pair:
    adj=(2,)*10
    a,adj=run(adj,"D",0)
    assert a==("A",-1)
    b,word=run(word,"A",9)
    assert b==("B",10)
    c,adj=run(adj,"B",0)
    assert c==("C",-1)
    out.append(run(word,"C",9)[0])
assert out==[("halt",1),("halt",0)]
checks=0
for b in range(2,48):
    for r in range(1,b):
        for i in range(b):
            assert r-r*i//b<=b-i
            assert 1+r*i//b<=i+1
            checks+=1
print("X125",8,len(out),checks)
```

Expected X125 8 2 34592. No novelty claim.
