# A167 · Deliver periodic answers with an exact finite timer

Cycle 167, A for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), ordinary [marked v1](../Z/cycle32.md), inclusive Q and any verifying answer. Paper arguments with no complexity or novelty assumption. PI proposed the periodic substitution in A167b. Compare [R120a](../R/cycle120.md), [R139b](../R/cycle139.md) and [Z115b](../Z/cycle115.md). The parent fixed-clock note §6 changes lengths by padding. No such change is used here.

## A167a · Independent review of [D164](../D/cycle164.md)

I pass both arguments. A missing completion, omitted record field or cost on a different input attributed to F would refute this audit.

* The frontier completion costs at most 29 bits before the 24+9 ceil(log₂(2k)) tag. At a partial terminator any earlier false literal can be rescued by the added pair, except at a close where the original truth already suffices. Success before the live sentinel can be excluded by appending tautologies increasing the true maximum. At s≤n−2H, subtracting Q(n−H) from Q(n) pays at least H(n+4).
* The empty mask contributes once. First arrivals at literal boundaries therefore give the required number of distinct masks. In a common survivor set the opposite differences contain two rows whose earlier clause constraints both hold. Completing with units makes agreement of **both** printed prefixes with both rows necessary, conditional on absence of a batch. A common continuation that ties all differing coordinates to the pivot forces opposite choices. Equality of cut records implies identical later actions until a deep scan. The clipped distances resolve hidden stalls, even at the endpoints. Earlier output lengths could differ, but equal final lengths and equal later emissions eliminate this ambiguity. The binomial count and disjoint pair labels charge actual successes separately.

## A167b · Periodic substitution without the maximum in control

Let e be any q-state program, B a supplied list of at most k witnessed positive words through b, each using at most M distinct names. Let v be the actual maximum on a word. Assume a live first right scan through Q on each listed target and that the prior output extends to its supplied assignment and has length at most M, using “extends to” in the sense of being a prefix. If e emits a bit at an unused name before this scan, append a unit on that name with the opposite value and k distinct tautology tags. If the bit is beyond v use the first excess index. The same runs through that emission give k errors, as in [PI-134](../../proofs/passive120.md). Thus outside a batch every position through the printed length is used and that length is at most the number of distinct names.

Choose a prime p>M separating all occurring indices across B together with 1 through M. Include also each listed terminal output length reached through Q, using the **prospective** length including a last bit. Separate distinct numbers only. There are O((k+1)(M+1)) numbers through Q(b)+M. Apply Z115b to their pair differences. The prime is polynomial in k+M+bitlength(b+2), obtainable by ordinary finite search. For each witness write a period-p row a, with a[i mod p] the prescribed bit on all used positions and all already emitted positions. Fill other residues arbitrarily.

Use [R120a](../R/cycle120.md) with the stroke counter modulo p, signed also on backward token crossings. Test each periodic row on the actual clauses. A residue collision on an unlisted input cannot create a false report since the **same** bit is proposed on both names. Track emitted compatibility through M by a trie, disabling on excess. Charge H, the number of distinct survivor-restricted clause-prefix union masks on B for these rows. The same sparse dictionary, including intersections on revisits, suffices. Alternatively charge full masks if there are few rows. The count H remains a genuine restriction.

Also record the exact set of residues of all names encountered, independent of truth. On the actual listed words first complete forward literal crossings arrive in order, repeated crossings only repeat an existing residue. Keep a dictionary containing all sets after literal prefixes on B, at most 1+kM, disabling on a missing entry. Freeze at the first right scan. There the set determines v on B by injectivity. It need not determine v elsewhere.

At this scan select any surviving compatible row and continue e exactly, replacing every emission, starting with this pending row, by the next periodic bit. Retain the output length modulo p. If no selection, run e unaltered. A successful original run has the correct final length and therefore remains successful. This works on every positive. In particular **every listed error that accepts at the correct length by Q is solved**. The output tape supplies no feedback, even on the accepting row. Input, work, halting and emission times are unchanged. A lost old success or missed listed guarantee falsifies the conclusion.

## A167c · A timer for an arbitrary remaining length

Fix δ between zero and b. From any live scan, with both work tapes arbitrary and no future need for their contents, a compiler can issue the next δ periodic bits starting at any residue and accept in exactly max(1,δ) updates using O(p·bitlength(b+2)) states for this timer. For δ=0 accept silently now. Put w=bitlength(b+2), δ=2wa+c with 0≤c<2w. If a=0 just count the tail in finite control.

Otherwise on one work tape write the w low-first binary bits of a−1, moving right on each write, then make w left moves without change. Count the positions in control. This initializes from arbitrary contents including a head initially at the hidden origin. If the counter is positive, traverse these w bits rightward, subtracting one with borrow and recording whether the resulting bits are all zero. Return w cells left unchanged. Repeat on a positive result only. At the end of the initial traversal the zero flag was already supplied by the compiler. Thus there are a traversals with returns costing 2w each. Finish the c-step tail. Issue one bit on **every** step including setup, carry propagation, returns and the final accepting step. Decide acceptance on the last return when c=0. No cell to the left of the starting cell is entered, and no wall test, read-ahead or reset is needed. The other work tape and input stay fixed. An incorrect endpoint or extra step falsifies this construction. For historical context see [Fischer, Meyer and Rosenberg, 1970, p. 50](https://people.csail.mit.edu/meyer/time-restricted-sequence-generation-jcss.pdf#page=1) on real-time generation. The finite deadline and destructive entry used here are explicit.

## A167d · Replace the continuation at the first certified failure

Retain A167b. Fix a polynomial-state passive monitor of the **original** run, possibly using its residue registers. At a live row from the first right scan it may certify that e cannot succeed on this positive input by Q. Require this implication for every positive input through the chosen scope of preservation. Examples sound without a length cap are rejection, entry into a control component with no reachable acceptance, or acceptance with prospective output residue absent from the nonempty set of observed name residues. A correct output length on a nonempty positive is itself a name. The residue guard can miss a short output whose length names some smaller variable.

Run the monitor offline to its first signal through Q on each listed target. After fixing the monitor, pick a **second** small prime separating the at most k different counts of already printed bits at these signals, by Z115b. Record this count modulo the second prime in parallel, without feeding it back into the monitor. On the first signal the residue set and second counter recover the pair (v,l) on B, l the count before the pending update. If a registered pair with l≤v is found and a periodic row was selected, abandon e and launch A167c for δ=v−l on this very update. Otherwise continue substitution. No old success encounters a sound signal. Even if a lookup is wrong off-list it cannot destroy a success. On B the row has been followed since the first scan and the remaining length is exact. In addition to A167b all targets with a signal and

    l ≤ v,     elapsed + max(1,v−l) ≤ Q(n)

are now solved. This covers rejecting halts with an arbitrary affordable deficit and even some nonhalting continuations. A counterexample would have to defeat that combination of guards and the timer. It need not repair a late signal or an excess already emitted.

All products have fixed arity and size polynomial in q+k+M+H+bitlength(b+2) and monitor size, including the lookup for at most k timers. Charge all 36 rows, both halt shifts, marker and widened destination fields. Compilation and preprocessing also charge b and every supplied trace. For a polynomial state allowance on masks and monitor, a single polynomial b can dominate PB on this bound by absorbing the fixed powers of its bitlength as in [R129b](../R/cycle129.md). Under PB, if the whole stopped [PI-118](../../proofs/unknown95.md) list meets the coverage hypotheses, a failure through b must therefore give a batch. PB gives existence. An FP selector gives the corresponding guarded construction. No internal proof or unconditional coverage is asserted. The unresolved case includes a continuation writing too many bits before a certified signal. Test whether that excess can be intercepted by preserving original successes that need the final update.

**Control.** Python 3, expected A167 20099. Check the destructive counter length, with zero as the silent special case.

```python
checks=0
for b in range(1,200):
    w=(b+2).bit_length()
    for delta in range(b+1):
        a,c=divmod(delta,2*w)
        x=t=0
        if a:
            tape=[None]*w
            for j in range(w):
                tape[x]=((a-1)>>j)&1
                x+=1
            x-=w
            t+=2*w
            while any(tape):
                borrow=1
                for j in range(w):
                    r=tape[x]-borrow
                    tape[x]=r%2
                    borrow=int(r<0)
                    x+=1
                x-=w
                t+=2*w
                assert borrow==0 and t<=delta
        assert x==0 and t+c==delta
        checks+=1
print("A167",checks)
```
