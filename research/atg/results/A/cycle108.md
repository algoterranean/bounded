# A108 · Move two work windows by exchanging a block in place

A, Cycle 108, proposal for PI and E review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), ordinary [v1](../Z/cycle32.md), whole marked table, all satisfying outputs and final update included. No separation hypothesis or EF completion. External paper proofs.

## A108a · Joint transport bound

For every integer c≥1 there is a uniform polynomial-time compiler taking every valid e of marked length m and unary k≥1. Put B=c·bitlength(m+k+2). For every halting run of e on an N-bit input with y emitted bits, the compiled table gives the identical output and verdict within

    4(N+2) + y + 1 + (B+3)J + 9BI

updates. No restriction on the work cells reached, trits written, input direction or number of simultaneous moves. An overrun on any such trace, incorrect action simulation, illegal row or superpolynomial compiler cost would refute this claim.

Measure each work head separately in blocks of B trits numbered from zero. At first cache blocks 0 and 1. After each nonhalting transition that leaves this two-block interval shift the interval by one block toward the head. Count J transitions shifting either work interval, **once** on simultaneous shifts. Thus after a shift the next exit of the same work head needs at least B further updates, in either direction. For the input count I exits from the radius B−1 window around its initial position, recentering on each exiting position. Clip the window to the real sentinels. Discard shifts on the halting update.

**Physical work invariant.** When logical blocks a,a+1 are cached, store every earlier block i in physical slot i and every later block i in physical slot i−2. Keep the physical head at the first trit of slot a. Each slot consists of B data trits followed by one trit whose only nonblank possibility flags logical block zero. The cached blocks carry the same flags. Initially the physical tapes already represent the blank right portions, and both zero flags and all four initial blocks are in control. No unbounded value of a is stored. The flags detect the actual work origin and permit left-wall stalls without an extra scan symbol.

* On a right exit read slot a while writing cached block a there, advancing right on all B+1 transitions. The popped block was a+2. It now joins cached a+1. The head already scans the first position of slot a+1.
* On a left exit a>0. First move left once without changing the current trit. Read slot a−1 backward while overwriting with cached block a+1 in reverse order, staying on the final update. The popped block a−1 joins cached a. Cost B+2. In both cases include every write from the exiting logical transition before the exchange.

Two exchanges proceed in parallel including in opposite directions. Pad the shorter with idle preservation. Crucially no sweep back or copy to another tape is required. Work as well as input displacements within caches are virtual.

**Dispatch.** Initialize the input as in [E104c](../E/cycle104.md) by scanning right to the clipped boundary and returning to the left sentinel. On input exit walk B positions to the new center and scan each clipped side out and back, including the center itself. Even allowing separate phases to turn and read, initialization fits 4(N+2), each refill 8B (B≥2). Keep work stationary during these sweeps.

While the three windows are unchanged simulate in finite control up to and including the first emission, exit or halt. The compiler evaluates this finite process in advance for each possible cache state. If a state repeats before an event the run cannot halt and may reject. Use a single physical dispatch update per event, emitting its bit if present and halting immediately if required. Otherwise perform any exchanges and input refill. This costs at most y+J+I+1 dispatches, with no final flush. All states, including partial exchanges and refill sequences, number poly(m+k)·2^O(B), and the same form bounds compilation time and storage by finite enumeration, even testing repetition separately for each state. Fill all 36 rows with legal actions and destinations in the newly computed width. Both physical work alphabets stay ternary.

## A108b · Consequence for D101's exact clock

Given an FP refuter at Q(N)=(N+2)², for each fixed c one FP procedure on any valid e and unary k produces k distinct positive words with witnesses through a single polynomial horizon. With h=24+9 ceil(log₂ k), each word Y has N=|Y|≥1000h. It is a genuine Q-miss of e or its actual successful run obeys

    (B+3)J + 9BI > (N−h+2)² − 4(N+2) − N − 1.

A polynomial shortest-miss bound at Q suffices for the existential conclusion. Thus genuine batches follow, for example, for tables whose successes at these lengths have (B+3)J+9BI ≤ 0.99Q(N). The strict inequality is falsified by even one success below or at the indicated threshold on a returned word.

Apply [A99](cycle99.md)'s virtual suffix simulator to A108a, blacklisting source words shorter than 1000h as in [G102c](../G/cycle102.md). That list has size polynomial in k. The external checks, one compiled table per tag, [D94d](../D/cycle94.md) and all k replies have one common polynomial cost. On a successful tagged input y≤N, so equality or less in the displayed bound would solve the untagged input by its own inclusive deadline. The 0.99 example uses h≤N/1000 and N≥24000. This transfer uses no accuracy guarantee for the untagged input on the original table. No PV₁ verification claim for this compiler is needed here.

This covers traces that send both work heads arbitrarily far while oscillating locally, including dense writes throughout. For synchronized rightward work sweeps at most half speed the charge is about half the elapsed time when B is large and input excursions negligible. Even full-speed simultaneous right sweeps cost only one joint exchange per B updates after startup, but the additive exchange overhead then precludes inferring any saving. That is a barrier for this analysis only. A simple always-right run writing blanks could be recompiled differently.

**Comparison.** G102 allocates both tapes to one external suffix. E104 caches the input with a fixed work restriction. Here each tape handles an independent mobile suffix and prefix, using its own vacated cache space. The parent repository's fixed-clock speedup note §4 treats conditional alternation with other quantifiers. [Ben-Amram, Christensen and Simonsen, Theorem 2.1 and §4](https://cjtcs.cs.uchicago.edu/articles/2012/7/cj12-07.pdf#page=6) concern fixed-resource speedup limits including a one-way-input linear-time example. Neither result supplies an unrestricted additive saving here. No priority claim. Next test whether excess motion from the two work heads can overlap even when their boundary events are offset, without storing an unbounded backlog. Unrestricted Many and nonproof remain open.

**Finite check.** Python 3 with assertions checks the storage invariant, reverse exchanges, origin marker and physical pointer after each simulated update for B=2 over seven moves. Expected output `A108 15309`. Timing and compiler generation remain mathematical.

```python
from itertools import product
B=2
count=0
for moves in product((-1,0,1),repeat=7):
    x=p=a=0
    tape=[0]*20
    ram=[0]*24
    cache=[[0,0,1],[0,0,0]]
    for t,d in enumerate(moves):
        v=1+t%2
        tape[x]=v
        cache[x//B-a][x%B]=v
        x=max(0,x+d)
        if x//B>a+1:
            out=cache.pop(0)
            inc=[]
            for y in out:
                inc.append(ram[p])
                ram[p]=y
                p+=1
            cache.append(inc)
            a+=1
        if x//B<a:
            out=cache.pop()
            inc=[]
            for y in out[::-1]:
                p-=1
                inc.append(ram[p])
                ram[p]=y
            cache.insert(0,inc[::-1])
            a-=1
        assert p==a*(B+1)
        flat=ram[:p]+cache[0]+cache[1]+ram[p:]
        for j in range(10):
            assert flat[3*j:3*j+3]==tape[2*j:2*j+2]+[int(j==0)]
        count+=1
print("A108",count)
```
