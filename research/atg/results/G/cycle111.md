# G111 · Preserving the sparse branch and charging every optimized error

G, Cycle 111, for independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary marked v1, all positive words, arbitrary satisfying answers, inclusive Q(n)=(n+2)². T is universal PV₁. No separation assumption.

## G111a · A clean branch despite two dirty work tapes

Fix rational 0<α≤1 and a positive integer a. For arbitrary e of marked length m and unary k≥1 use [G108](cycle108.md)'s P,H with 2k indices. Put L=4H and R=(m+k+H+2)^a. There are 2k polynomial-size simulators g_i. Every supplied witnessed miss on any g_i yields one of the following by T-verified polynomial conversion.

* A k-batch of genuine e-errors.
* The **unchanged** preimage F, a genuine e-error of length ≥H whose first P tokens have fewer than αP complete literals.
* A dense recoding Y with the corresponding header i, positive at the same length. It is either a genuine e-error or an actual success where a work head reaches L **before** 2H+2+L updates have elapsed or the input returns to the first H positions after reaching H+R+1. Include the left sentinel among the return positions.

The change from G108 is that **no motion escape is possible on the sparse branch**. This permits counting different errors even when sparse inputs collide across all simulators. A violated implication or superpolynomial compiler would disprove the claim.

**Proof.** For the first H+1 physical updates advance through the raw prefix as in [D94a](../D/cycle94.md), simulating the unmodified e on both physical work tapes. Keep all three positions in control and compute input symbols from the prefix seen so far. Hold halts and buffer all emissions. On a short word abandon this simulation at its right sentinel and use the precomputed short trie. The answer fits, including n=0.

For a sparse prefix continue this very simulation, parking the input at H+1 until the virtual head arrives and then following it directly forever. The work tapes are already exact. On a dense prefix discard the simulated prefix including its buffered emissions and load the precomputed state, output and virtual work tapes at H+1 on the G108 recoding instead. As in [R109](../R/cycle109.md) park the physical input at H+1 during virtual prefix visits, tracking positions through H+R. In the tail use the identical raw position. At first reaching H+R+1 switch to ordinary direct tracking permanently. A successful e run permits a disagreement in this input simulation only under the stated long return.

In the next H+1 updates on the dense branch continue e virtually, including outputs. Rewind both physical work heads to zero concurrently by their known offsets, waiting out leftover updates. Neither can be beyond cell H+1, and only cells below L can ever have been dirtied. At elapsed 2H+2 the virtual work heads are still strictly below L. Now apply G108's commitment rule separately. The advancing physical position after u further updates is min(u,v) for logical position v until first reaching L. All cells strictly below the physical position are current. On advance write the stored value, incorporating that update's changes. On retreat committed cells can become virtual again. At the first crossing of L the entire tape agrees, since every earlier dirty cell has been overwritten and all farther cells are virgin, unless the stated early crossing occurred. Reject on a premature crossing. Normal movements resume without origin markers. No advance time is charged to either simulated transition stream.

Drain the chosen buffered output from update H+2, sending one available bit per step after appending the new emission. If at most H bits were emitted logically through 2H+1 the queue has caught up by then, including held halts. Otherwise on any e success use G108's 2H-bit prefix completion and k extensions to obtain genuine errors. Thus a successful comparison can only escape as stated. Polynomial control suffices for two prefixes of work trits, the queues, positions, trie, state and recoding, using poly(m+R)·2^O(H) states. Verify by length induction on the explicit configuration lists with head positions, physical prefix equality, dirty range and ordered outputs, then use [PI-89](../../proofs/induction65.md). This is a paper argument.

## G111b · Minimum count localized to sparse original errors

Take p at least m and all simulator sizes, arbitrary unary b, and [Z110b](../Z/cycle110.md)'s outputs. The very same minimum-count comparison now yields one of

1. a k-batch of e through a fixed polynomial in p+b+k+2,
2. j distinct genuine **sparse** e misses through b,
3. k distinct successful e runs through b with one of the stated motion escapes, on different headers.

Apply the second Z110b procedure to each g_i and use G111a on the returned j words. If some row has only sparse words, those j words are already distinct. Otherwise choose one tagged output per row. At least k selected outputs are genuine errors or at least k are successes. Indices separate even images of different preimages. The 2k simultaneous calls are polynomial, without exponent iteration, and the explicit array counts are T-verifiable. A failure on such a list falsifies this extraction.

Without a batch through this polynomial Z110b ensures j is the actual minimum through b over all tables of size ≤p. PB gives j≥1 with b chosen at its fixed exponent. With a correct FP selector covering the same widths use its response on f if j=0, then Z110b's first procedure. This yields the corresponding FP and T-verified statements with those selector assumptions. Thus even one sparse error fewer than the minimum over **all** words at the larger budget forces k tagged motion witnesses or an original batch. No conclusion of unrestricted Many follows. Next seek a transformation covering long unary prefixes on which the sparse count concentrates.

Compare the parent fixed-clock note §6 and [CNF scrambling](https://www.cs.cmu.edu/~mheule/publications/pos18.pdf#page=3). Neither supplies a timing result here. No priority claim. Reproduce G108's commitment test and the following Python 3 control for dirty prefixes. Expected G111 324.

```python
count=0
for H in range(3,30):
    for p in (0,1,H,H+1):
        for v in (0,H+1,2*H+2):
            assert max(0,p-H-1)==0 and p<4*H and v<4*H
            count+=1
print("G111",count)
```
