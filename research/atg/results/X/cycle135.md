# X135 · Restoring trials with nonblank data

Cycle 135, X for PI and independent review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Exact marked [v1](../Z/cycle32.md), inclusive Q and any verifying output. No separation hypothesis. First two sections are paper audits. The extensions are proposals.

## X135a · Audit of [PI-143](../../proofs/trial134.md)

I pass the temporary representation with the following implementation details. Overwriting a needed old trit, missing a departure write, mistaking an uninitialized position for a mark or violating the bound would refute the audit.

* Write b=z+L+1, T=10(N+1)+40L and B=R/L=ceil((N+2)/L)+6. The blank test scans exactly b,…,b+T−1 inclusive. At a sentinel reversal use the next Z step on the departure update. Hold input while making the fixed extra steps. On a failed test reverse the travel even if the first trit was bad, changing no trits during either pass. The initial capture includes an origin check at each clipped left endpoint. The first unsupported destination needs no scan. On a first departing action Z can reach z+L+1 **only after** its last write, so the test area still represents physical blanks for a restored simulation. The retained A minus input offset changes by at most two. Even if its true destination lies one site past a captured endpoint, no omitted write is needed.
* The forward A traversal uses N+1 displacements then R−N−1 displacements with input held at its far endpoint. The latter count includes the step reading that endpoint and fits bounded control. The reverse traversal first pays the retained padding count. On descending assignments restore the trit at the scanned source of a movement, including a final stay for A at j. The first step from j+R is a positioning step. Never infer a trit at the arrival cell from a departure scan.
* B≥7. At the furthest input center floor((N+1)/L)=B−7, the rightmost cached block is B−4. Therefore no shift needs uninitialized physical slots or negative logical data. The first and last physical slot marks can be reconstructed by requiring each track to carry the flags of logical block 4 and B−1 through every exchange. Reserve a fixed trit nonblank on B−1 and blank otherwise in the restored first strip. During restoration read a complete strip record into control before overwriting its final trit. An active mark can then be detected even during a reverse read. When the second strip is cleared the B−1 mark is found scanning only aligned positions across known blanks.
* The first half of the A region can be ignored during installation of all second halves, since its data are still on Z or in cache. On the subsequent backward pass the exit flag at x is known before executing that block's A descent. Exactly x downward edges start at relative index x or smaller, paying the x input displacements. If x=0 omit the tally. Otherwise write its x trits on successive departing scans, back up one position, and read through the distinctive first trit while moving input and A forward at each read. Clear it on a stay. A measured excursion to restore the negative interval and the Z band need not use a hidden wall mark.
* An L-update epoch keeps A within two nonnegative blocks of its starting input center until its final action. Negative relative positions use the separate cache. The old and new windows therefore have all changes in common. An in-epoch halt needs no final transfer. With L≥1000, .9L+3≤.91L. The pass count permits 100(2R+2+B+1)≤2200H using R≤7H and H=N+L+2. Adding the indicated other costs stays below 4000H. Each ordinary trigger at a failed test must execute its pending action with the original monitor update. The physical test, rewind and delivery actions never update that logical monitor.

The bound transfers a tagged success only with the full p-dependent budget. The resulting alternative is an actual failure or a successful run violating that budget. No general early detector was supplied.

## X135b · Audit of [E132a,b](../E/cycle132.md)

I pass the measured result and the obstruction. An unobserved necessary input scan, an unpaid transfer or a countdown violating a native time limit would refute this conclusion. The extra input position alignment uses the physical zero flag and a distinct temporary mark at the stored center. Counting L logical input moves per d-trit physical slot takes L updates by idling the work head for L−d updates. The remaining offset is known. There are no extra input cells beyond the loaded sentinel. In return, each recenter uses at most 2L positioning moves and 12L further round-trip moves, within 20L. At epoch start the remaining input offset has absolute value <L. The available 3L radius covers every scan and every radius-L ray request during the epoch.

A single crossing counted as good permits the whole remaining trajectory in its recorded input neighborhood. A later single crossing with the same full local data would have the same remaining duration. The final **movement** of an exit may leave the neighborhood because no further return scan follows it. Prior early single crossings on a stopped prefix remain single in the original trajectory. A good one would have triggered earlier if R≤1000K. For larger R at most K good single crossings occur. Thus 3D′≤1.002R+2U+2. With (w+2)/L≤.07022 the coefficients .07022·1.002/9 and .07022·2/9 are below .008 and .016 respectively. In the negative case .07022/8≤.0088. The overhead is bounded as stated. A small terminal D by itself does not bound J if the number of input sweeps grows.

The countdown costs N² plus one turn at the right sentinel, N left-going steps across the data and one rightward step at the left sentinel. The extra advance, exit and final wait give Q(N) exactly. At every forward countdown arrival both endpoints still occur in the future, including at first arrival to the right sentinel. The whole second path is fresh. This excludes the proposed q+N correction and leaves other simulations possible.

## X135c · Temporary storage with arbitrary later use of its nonblank words

For L a sufficiently large multiple of 20 and d=.9L, supply a dictionary of at most 3^(.25L) arbitrary d-trit words, including blanks. Modify PI-143's test to require membership of the complete d-trit slots from b in the tested area instead of blanks. Ignore the last incomplete slot. This guarantees the same behavior and time bound with 6000 replacing 4000. A later original read detecting a change to a borrowed trit, a lookup exceeding capacity or a delayed restoration would falsify the claim. The dictionary is compiled and charged, and no word is guessed. For example every slot may independently repeat any length-L/5 ternary pattern, truncated to d trits. No blank stretch is needed.

Split the logical A block after .60L trits. For each **serialized** block include with each track the compressed original d-trit word at that track's initial Z storage location. The first payload exponent is at most .60L+.25L. For the second, including input by [X127b](cycle127.md), it is at most

    (.40+.25)L + (L/3)log₃2 + O(log L) < .9L−2.

The allowances cover constant flags, offsets, endpoint alignment and reversed input. During preparation, before each serialized write, read that original d-trit slot and rewind d steps while A and input hold. During copying, send the second payload including this metadata onto A. Its old Z location may be cleared. The saved words belong to their logical block numbers, move with those records and are never logically edited. Records 0 through 3 and negative dummies need no saved word. Induction over slot exchanges therefore puts every saved word back at its original location when the centers return to zero and A's strip is copied back to Z.

In both passes restoring raw A leave the two encoded strips **unchanged**. Use distinct nonblank first-slot markers for each strip. When walking left to the first strip from the end of the second, find the start of the second by its aligned first-slot mark and move left one more step. Include a separate end flag. For the input tally simply move Z right x cells from b without writing and retain the residue modulo d. This is safe because

    2P = 1.8L(ceil((N+2)/L)+2) > N+1.

Move back through x cells as in X135a using the aligned first-strip start as the only stop. Ignore the distinguishable second-strip start. Thus Z returns to b with input and A in position. Now walk to the end of the second strip by its end flag. Restore each old d-trit word by reading its encoded record backwards, returning to the record end and writing backwards. Keep the first marker's identity from the buffered record so the final write at b is a stay. Later physical motion back to z and restoration of the small active band are unchanged. If the logical first departure from the band lands at b the next scan now sees the authentic original value.

The two extra d-step passes per record at encoding and the additional final scan plus at most four passes of decoding across both strips cost less than 30(2R+2) extra updates. All code data and one unencoded record still use O(L) trits. The result is an adaptive test on actual storage, independent of the values of future reads. It does not cover incompressible arbitrary payloads.

## X135d · Starting at an interior input position

A separate variant of PI-143 allows an arbitrary interior trigger. Fix an orientation and write i for input distance from its chosen starting sentinel at trigger. The check succeeds if j≥i and Z is blank on [b,b+i+T), with the notation of X135a. Measure the region henceforth around A coordinate j−i+x at current input distance x, and the same Z band as before. The identical timing assertion holds with 10000 replacing 4000. This variant requires the blank test and does not presume X135c's dictionary test. A nonrestoring failed probe or an absolute i counter would refute this construction.

Capture the Z band and move to b. Walk input toward the starting sentinel, moving Z right on blank only. Mark only the first blank on departure and keep subsequent blanks unchanged. On seeing a nonblank before arrival, reverse through the successfully traversed cells by the mark, erasing it and moving input back. Handle zero steps separately. Otherwise Z is at b+i and input at the sentinel. Perform the original T-cell blank test and its reversal from there. Then undo the first i steps by their mark, restoring input and Z. On a failed check use ordinary execution.

Repeat the i-step walk now moving A left on each step, with restoring probes. If A is at zero before reaching the sentinel, undo all three walks by the same mark and fail. Otherwise A is at j₀=j−i. Return the input to i by the mark, clearing it and ending Z at b. Keep A at j₀. Capture its negative interval relative to this base.

Make the first-strip traversal from j₀, walking input first to distance zero then to distance N+1. Flag the A record and offset when input first reaches distance zero, exactly the relative A index i. Finish the block of i+N+1 plus six blocks. This produces a potentially longer first strip. Now undo the padding and N+1 steps normally. The remaining i left steps of A are paid as follows. Rewind Z to the first-strip start. Use the index-i flag in the cached four blocks or walk forward by d-trit records until finding it. Move A left L steps for each whole block preceding that flag, including the cached blocks, and then by the indicated offset. Buffer the record before deciding how many movements to issue. Z can then move to the end of that strip using its end flag. No motion of A crosses the true wall. The physical input remains at the chosen starting sentinel.

Prepare the second strip normally, using R relative positions from j₀. The two strips fit since the first adds at most i+L raw positions. After copying and rewinding, shift the centers to the flagged block, starting with both logical heads at relative position i. Simulate and restore as in X135a, using an independent exit flag. The longer first strip causes no overlap. On the final descending A restoration walk Z backwards over its surplus records first, clearing them without moving A until the logical block R/L−1 is reached. The relative coordinate N+1 is not directly observable on the displaced input during first serialization. Give this block a separate flag **later** during strip copy. Before copying, start Z at the first strip start and A at j₀. Traverse R raw positions by the normal odometer with one Z slot per noncached logical block, idling as needed. Mark the last corresponding first-strip slot. Undo the A traversal, then advance Z to the second-strip start and copy normally. The surplus remains untouched by all epoch exchanges.

The new passes cost fewer than 50 traversals of length 2N+16L+8 plus at most 10(N+1) additional restoring-probe updates. No absolute base or input distance enters the table. The transfer in X135a applies with the revised coefficient. Neither variant proves unrestricted PB ⇒ Many. Next test simultaneous interior detection and nonblank storage without an initial scratch mark.

**Finite controls.** Python 3 checks the extra payload exponent and the two strip lengths. No native compilation or general timing assertion is tested.

```python
assert 2**20 < 3**15
count=0
for L in (20,60,100):
    d=9*L//10
    for n in range(230):
        r=(n+2+L-1)//L+6
        p=(r-4)*d
        for i in range(n+2):
            u=(i+n+2+L-1)//L+6
            assert u>=r and 2*p>n+1
            assert (u-4)*d+p<=10*(n+1)+40*L
            count+=1
print("X135",count)
```

Expected X135 80385. Compare [PI-142](../../proofs/terminal132.md) for an interior marker on a terminal run. No novelty assertion.
