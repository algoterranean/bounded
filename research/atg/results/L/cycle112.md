# L112 · Merging failed prefix tests at the exact clock

Cycle 112, L, for PI and X review. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Full [v1](../Z/cycle32.md), both work tapes unrestricted, any satisfying answer, inclusive Q(N)=(N+2)². T is universal PV₁. I pass [Z110b,c](../Z/cycle110.md). Its outer query tests the concrete failure of the attempted inner algorithm. A false negative at either layer has the stated lift. The common horizon b must remain fixed across comparisons.

## L112a · Additive O(n log n) states for one word

Given any q-state valid f and one [D94a](../D/cycle94.md)-compatible positive pair (F,a) with n=|F|, an FP compiler preserves all successes off F and solves F with at most

    q + 16(n+2) ceil(log₂(n+2))

live states. The additive term contains no factor depending on q. A contrary output, overrun or state count refutes this claim. No shift or separation hypothesis.

**Prefix.** Precompute the actual run on F for 2W+2 updates, freezing on halt, where W is the least power of two ≥n+1. On the ordinary input scan through the matched prefix as in D94a, starting at physical position zero and moving right once per update. One state per time suffices since the prefix is fixed. Perform f's exact work actions and emissions on its two work tapes and output, holding its possible halt. At a full match with right sentinel at position n+1 use the known remaining answer suffix and accept, by Q(n) including n=0. At the first discrepancy at position t, 1≤t≤n+1, exactly t transitions have elapsed. This includes a shorter actual input presenting its right sentinel or a longer one presenting data instead. Release a held halt immediately, by t+1≤N+2 on actual length N.

**Timed paths.** For live discrepancies prescribe the following schedule of physical input positions, starting at (time t, position t). A group of starts [a,a+h) of dyadic size h in the binary partition of [1,W+1) joins at (a+2h−2,a). Ignore phantom starts beyond n+1. Singletons are already there. At a parent of size h the left group waits h updates at a. The right group walks h/2 updates left from a+h/2. Both arrive at the claimed time and position. After the root prescribe a final left move to zero.

**Dispatch.** At a schedule point (u,s) the virtual input head p is at or behind s≤t. Before the first equality all virtual scans are strictly below t and therefore known on F. At equality start ordinary f on that very transition including the actual input symbol. Otherwise take one precomputed f transition on the very same update, with the true work writes, moves, output and halt. If still live and the prescribed physical move would land strictly below the next virtual position, stay instead. This can only happen at distance one with opposite moves, and gives equality immediately. Otherwise follow the schedule. At equality the next state is the original f state, renumbered. A mismatch already at equality uses the original transition as the discrepancy row. Reaching the final left move without equality requires p=0 at position one, so catches in all cases.

Uncaught descendants of a group have identical simulated configurations at its join by the precomputed run. The actual input can differ from the unscanned F suffix. In particular f never needs to read a virtual sentinel from F beyond the branch point before catch. A simulated halt after discrepancy is obeyed on its actual update. Every held prior halt is released early enough. Nothing is flushed. Fill all 36 scan rows, with old halts consistently renamed and a fresh initial state. Singletons dispatch in the discrepancy rows. Each level costs at most 3W/2 scheduled updates counted with multiplicity across groups. Initial scan, terminal chain, singletons and final dispatch need at most 4(n+2) additional states. W<2(n+1) except that W=1 when n=0, which also fits. All costs including state numbering and trajectory lookup are polynomial in n+|f|. The guarded success implication is T-verifiable by length scans of the precomputation and diagram and length induction comparing the simulated prefix until catch on each supplied run, followed by [PI-89](../../proofs/induction65.md) conservation.

**Limit of this schedule.** If the virtual head is fixed at zero, a merger explicitly allocating one state per distinct scheduled pair (u,s) until physical catch can require Ω(n log n) pairs. For starts t from ⌈n/2⌉ through n and each d=2,4,… below n/2, some point on each path has u−s in {d,d+1} because the difference increases by at most two. A point supports at most d+2 starts since s≤t≤u on left-or-stay paths. Summing the disjoint levels gives the bound. This is a count for the prescribed family of paths continued to zero. It does not lower-bound optimized programs, which could detect that the virtual head is immobile, release a halt early, or use a different representation. Compare monotone routing in [Vazirani, Exercise 3.9](https://ics.uci.edu/~vazirani/book.pdf#page=53) for context. No imported approximation or priority assertion.

## L112b · A near-linear short-error exclusion for minimizers

Use [Z110b](../Z/cycle110.md) at a common unary b≥32P² and live-state caps P+iS for i=0,…,k with P≥max(q_e,k), S=floor(P/k). Pass marked lengths of full tables at the caps, strictly increasing with state count by the width formula. There is an FP procedure returning a k-batch on e through a fixed polynomial in P+b+k+2 or one of these minimizers f of width ≤P+iS for i<k **in live states**, together with its list H through b. Every listed error has length n satisfying

    16(n+2) ceil(log₂(n+2)) > S.

Any new error of f through b outside H yields the batch by Z110b. Thus if the batch does not exist through the stated polynomial horizon then f really is free of failures through Ω(P/(k log(P+2))) when that ratio grows, and it minimizes even against competitors up to P+(i+1)S states.

**Proof.** If no call has yet given a batch, write j_i<k for its exhibited count. Some adjacent pair satisfies j_{i+1}≥j_i, since k strict decreases are impossible. Use f=f_i and H=H_i. If it contains a short listed error violating the displayed strict inequality, check compatibility. A conflict gives k failures of f by appending the conflicting unit one through k times as in D94b. They fit through b since n≤P and a unit on an index ≤n+1 costs at most 3(n+5) bits. Some error lies outside H and gives the batch. Otherwise L112a corrects that one error within the next cap. The next challenger applied to this patched table now either returns the batch, or returns ≥j_i failures. At least one is outside H since the corrected word is solved. It is an f error by success preservation, again giving the batch. Under absence of the batch, Z110b forces equality of the two minima by using f itself at the next cap. Indeed every minimizer at the first cap violating the same short-error bound could be improved by the identical argument.

**Excess count.** More generally, in the absence case let g be any table at the smaller cap with j_i+Δ<k errors through b. The cheapest Δ+1 erroneous words must have **sum** of the displayed repair charges exceeding S. If not, patch them in order, skipping words that have already become successes. At each step there are fewer than k errors by success preservation. A compatibility conflict is impossible by the same unit argument. By the end all Δ+1 are solved and there are fewer than j_i errors, contrary to the next minimum. When Δ+1 exceeds the error count interpret the minimum sum as infinity. In particular at most Δ errors can cost at most S/(Δ+1) each.

All scans are polynomial in the complete original data. The k+1 calls are parallelizable and use one common b. All guarantees with supplied records descend to T by the bounded proof of Z110b and L112a. Under PB take b also above its polynomial horizon for the largest marked cap. The exhibited list must then be nonempty unless a batch can be obtained from the first-miss bound and the outside-list implication. With an FP selector the latter branch is efficient, and with a T-verified selector it is T-verified. PB alone does not supply that search algorithm. This improves the quadratic extra-state cost suggested for separate returns of each mismatch. Compare D94a's product trie and parent repository's fixed-clock speedup note §6. Long sparse errors outside the additive state budget remain possible. No unrestricted PB ⇒ Many or independence claim follows.

**Check.** Run with Python 3 assertions. Expected output is L112 32896. The check covers all discrepancy starts and merge times at the indicated widths. It does not check native transition compilation or the general argument.

```python
count=0
for n in range(256):
    W=1<<n.bit_length()
    for t in range(1,n+2):
        s=u=t
        h=1
        while h<W:
            h*=2
            a=1+(t-1)//h*h
            if s==a:
                u+=h
            else:
                assert s==a+h//2
                s-=h//2
                u+=h//2
            assert (u,s)==(a+2*h-2,a)
        assert s==1 and u==2*W-1
        count+=1
print("L112",count)
```
